process.env.TZ ||= 'Africa/Lusaka';
import express from 'express';
import QRCode from 'qrcode';
import { randomBytes, scryptSync, timingSafeEqual, createHash } from 'node:crypto';
import { writeFile } from 'node:fs/promises';
import path from 'node:path';
import { db, tx, newCode, newPin, getSetting, setSetting, uploadDir } from './db.js';

const app = express();
const root = import.meta.dirname;
const PORT = process.env.PORT || 3000;
app.set('trust proxy', 1);
app.disable('x-powered-by');
app.use((req, res, next) => {
  res.set({
    'Content-Security-Policy': "default-src 'self'; img-src 'self' data: blob:; object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'self'",
    'X-Content-Type-Options': 'nosniff',
    'Referrer-Policy': 'same-origin',
  });
  next();
});
app.use(express.json({ limit: '100kb' }));

// ---------- helpers ----------
class Fail extends Error {
  constructor(status, message, extra) { super(message); this.status = status; this.extra = extra; }
}
const text = (v, max) => (typeof v === 'string' ? v : '').trim().slice(0, max);
const sha = (s) => createHash('sha256').update(s).digest('hex');
const prepared = new Map();
const sql = (s) => prepared.get(s) || prepared.set(s, db.prepare(s)).get(s);
const all = (s, ...a) => sql(s).all(...a);
const get = (s, ...a) => sql(s).get(...a);
const run = (s, ...a) => sql(s).run(...a);
// A working day ends at 4 in the morning, so a late night stays together in Sales and order numbers do not restart at midnight.
const dayOf = (d = new Date(Date.now() - 4 * 36e5)) => `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;

// Railway sends requests through changing machines and gives the visitor's own address in X-Real-IP.
// Elsewhere that header could be faked, so it is only used there.
const onRailway = !!process.env.RAILWAY_PROJECT_ID;
const visitor = (req) => (onRailway && req.get('x-real-ip')) || req.ip;
const hits = new Map();
function limit(key, max, ms, count = true) {
  const now = Date.now();
  const list = (hits.get(key) || []).filter((t) => t > now - ms);
  if (list.length >= max) throw new Fail(429, 'Too many tries. Wait a few minutes, then try again.');
  if (!count) return;
  list.push(now);
  hits.set(key, list);
}
setInterval(() => { for (const [k, l] of hits) if (l.at(-1) < Date.now() - (k.endsWith(':day') ? 864e5 : 9e5)) hits.delete(k); }, 6e4).unref();

// ---------- live updates to staff screens ----------
const streams = new Set();
let liveBody = null, telling = null;
// Orders that arrive together are announced together, at most 4 times a second.
function notify() {
  liveBody = null;
  telling ||= setTimeout(() => { telling = null; for (const s of streams) s.write('data: change\n\n'); }, 250);
}
setInterval(() => { for (const s of streams) s.write(': keep-alive\n\n'); }, 25000).unref();

function withItems(orders) {
  return orders.map((o) => ({ ...o, items: all('SELECT name, price, qty, note FROM order_items WHERE order_id = ? ORDER BY id', o.id) }));
}

// ---------- customer API ----------
const menuData = () => ({
  open: getSetting('open') === '1',
  categories: all('SELECT id, name, image FROM categories ORDER BY sort, id').map((c) => ({
    ...c,
    items: all('SELECT id, name, description, price, image, available FROM items WHERE category_id = ? AND deleted = 0 ORDER BY sort, id', c.id),
  })),
});
const tableByCode = (code) => {
  const t = get('SELECT * FROM tables WHERE code = ? AND active = 1', String(code));
  if (!t) throw new Fail(404, 'This table code is not in use. Scan the code on your table again, or ask a member of staff.');
  return t;
};
// Only someone at the table can read the code printed on its card. Wrong tries are counted so it cannot be guessed.
function checkPin(req, table) {
  const pin = text(req.body?.pin, 10), who = `pin:${table.id}:${visitor(req)}`;
  // Everyone on the restaurant Wi-Fi shares one address, so there is room for honest typing mistakes.
  const tries = [[`${who}:now`, 20, 9e5], [`${who}:day`, 60, 864e5]];
  if (!pin) throw new Fail(403, 'Type the 4-digit code at the bottom of the QR card on your table.', { pin: true });
  for (const t of tries) limit(...t, false);
  if (same(pin, table.pin)) return;
  for (const t of tries) limit(...t);
  throw new Fail(403, 'That code is not right. Check the 4 digits at the bottom of the QR card on your table.', { pin: true });
}
const publicOrder = ({ key, number, table_label, customer, note, total, status, created_at, paid_at, items }) =>
  ({ key, number, table: table_label, customer, note, total, status, created_at, paid: !!paid_at, items });

app.get('/api/menu', (req, res) => res.json(menuData()));
app.get('/api/table/:code', (req, res) => res.json({ label: tableByCode(req.params.code).label }));

app.post('/api/table/:code/orders', (req, res) => {
  const table = tableByCode(req.params.code);
  const b = req.body ?? {};
  if (!/^[a-f0-9]{32}$/.test(b.key)) throw new Fail(400, 'The order could not be read. Refresh the page and try again.');
  // The same key sent twice (slow network, double tap) returns the first order instead of making another.
  const existing = get('SELECT * FROM orders WHERE key = ?', b.key);
  if (existing) return res.json(publicOrder(withItems([existing])[0]));
  checkPin(req, table);
  if (getSetting('open') !== '1') throw new Fail(409, 'We are not taking orders right now. Please ask a member of staff.');
  if (!Array.isArray(b.items) || !b.items.length || b.items.length > 50) throw new Fail(400, 'Add at least one item to your order.');

  const lines = [];
  const gone = [];
  const seen = new Set();
  for (const l of b.items) {
    const id = Number(l?.id), qty = Number(l?.qty);
    if (!Number.isInteger(id) || !Number.isInteger(qty) || qty < 1 || qty > 20 || seen.has(id)) throw new Fail(400, 'Choose between 1 and 20 of each item.');
    seen.add(id);
    const item = get('SELECT * FROM items WHERE id = ? AND deleted = 0 AND available = 1', id);
    if (item) lines.push({ item, qty, note: text(l.note, 140) });
    else gone.push(id);
  }
  if (gone.length) throw new Fail(409, 'Something in your order has just sold out, so we removed it. Check your order and send it again.', { gone });
  const total = lines.reduce((s, l) => s + l.item.price * l.qty, 0);
  if (total !== b.total) throw new Fail(409, 'A price has changed. Check the new total, then send your order again.', { refresh: true });
  limit(`order:${table.id}`, 60, 6e5); // room for a big party ordering on separate phones

  const order = tx(() => {
    const day = dayOf(), now = Date.now();
    const number = get('SELECT COALESCE(MAX(number), 0) + 1 AS n FROM orders WHERE day = ?', day).n;
    const id = run('INSERT INTO orders (key, day, number, table_id, table_label, customer, note, total, created_at, updated_at) VALUES (?,?,?,?,?,?,?,?,?,?)',
      b.key, day, number, table.id, table.label, text(b.customer, 40), text(b.note, 300), total, now, now).lastInsertRowid;
    for (const l of lines) run('INSERT INTO order_items (order_id, item_id, name, price, qty, note) VALUES (?,?,?,?,?,?)', id, l.item.id, l.item.name, l.item.price, l.qty, l.note);
    return get('SELECT * FROM orders WHERE id = ?', id);
  });
  notify();
  res.status(201).json(publicOrder(withItems([order])[0]));
});

app.post('/api/orders/lookup', (req, res) => {
  const keys = (Array.isArray(req.body?.keys) ? req.body.keys : []).filter((k) => typeof k === 'string').slice(0, 30);
  const rows = keys.map((k) => get('SELECT * FROM orders WHERE key = ?', k)).filter(Boolean);
  res.json(withItems(rows).map(publicOrder));
});

app.post('/api/orders/:key/cancel', (req, res) => {
  const r = run("UPDATE orders SET status = 'cancelled', updated_at = ? WHERE key = ? AND status = 'new' AND paid_at IS NULL", Date.now(), req.params.key);
  if (!r.changes) throw new Fail(409, 'The kitchen has already started this order. Ask a member of staff if you need to change it.');
  notify();
  res.json({ ok: true });
});

app.post('/api/table/:code/call', (req, res) => {
  const table = tableByCode(req.params.code);
  const type = req.body?.type;
  if (!['waiter', 'bill'].includes(type)) throw new Fail(400, 'Unknown request.');
  // A customer with a recent order here has already shown they are at the table.
  const keys = (Array.isArray(req.body.keys) ? req.body.keys : []).filter((k) => typeof k === 'string').slice(-30);
  if (!keys.some((k) => get("SELECT 1 FROM orders WHERE key = ? AND table_id = ? AND status != 'cancelled' AND created_at > ?", k, table.id, Date.now() - 6 * 36e5))) checkPin(req, table);
  // Tapping again while staff are on their way changes nothing.
  if (!get('SELECT 1 FROM calls WHERE table_id = ? AND type = ? AND done_at IS NULL', table.id, type)) {
    limit(`call:${table.id}`, 10, 3e5);
    run('INSERT INTO calls (table_id, type, created_at) VALUES (?, ?, ?)', table.id, type, Date.now());
    notify();
  }
  res.json({ ok: true });
});

// ---------- staff account ----------
const setupCode = process.env.SETUP_CODE || randomBytes(5).toString('hex');
const LIFE = 30 * 864e5;
const hashPw = (pw, salt) => scryptSync(pw, salt, 64);
const same = (a, b) => timingSafeEqual(Buffer.from(sha(String(a))), Buffer.from(sha(String(b))));
const cookieOf = (req) => /(?:^|;\s*)sid=([a-f0-9]{64})/.exec(req.headers.cookie || '')?.[1];
const cookieOptions = (req) => ({ httpOnly: true, sameSite: 'strict', secure: req.secure, path: '/' });

function startSession(req, res) {
  const token = randomBytes(32).toString('hex');
  run('DELETE FROM sessions WHERE expires < ?', Date.now());
  run('INSERT INTO sessions VALUES (?, ?)', sha(token), Date.now() + LIFE);
  res.cookie('sid', token, { ...cookieOptions(req), maxAge: LIFE });
}
function signedIn(req) {
  const t = cookieOf(req);
  return !!t && !!get('SELECT 1 FROM sessions WHERE token_hash = ? AND expires > ?', sha(t), Date.now());
}
function savePassword(username, pw) {
  const salt = randomBytes(16).toString('hex');
  run('INSERT INTO staff VALUES (1, ?, ?, ?) ON CONFLICT(id) DO UPDATE SET username = excluded.username, salt = excluded.salt, hash = excluded.hash', username, salt, hashPw(pw, salt).toString('hex'));
}
const checkPassword = (s, pw) => timingSafeEqual(hashPw(String(pw ?? ''), s.salt), Buffer.from(s.hash, 'hex'));
function goodPassword(pw) {
  if (typeof pw !== 'string' || pw.length < 8 || pw.length > 200) throw new Fail(400, 'Use a password with at least 8 characters.');
  return pw;
}

app.get('/api/staff/session', (req, res) => res.json({ signedIn: signedIn(req), needsSetup: !get('SELECT 1 FROM staff') }));
app.post('/api/staff/setup', (req, res) => {
  limit(`setup:${visitor(req)}`, 10, 9e5);
  if (get('SELECT 1 FROM staff')) throw new Fail(409, 'The staff account already exists. Sign in instead.');
  if (!same(req.body?.code ?? '', setupCode)) throw new Fail(403, 'That setup code is not right. It is shown where the website was started.');
  const username = text(req.body.username, 40);
  if (!username) throw new Fail(400, 'Enter a username.');
  savePassword(username, goodPassword(req.body.password));
  startSession(req, res);
  res.json({ ok: true });
});
app.post('/api/staff/login', (req, res) => {
  limit(`login:${visitor(req)}`, 10, 9e5);
  const s = get('SELECT * FROM staff');
  const ok = s && checkPassword(s, req.body?.password) && s.username.toLowerCase() === text(req.body?.username, 40).toLowerCase();
  if (!ok) throw new Fail(401, 'The username or password is not right.');
  hits.delete(`login:${visitor(req)}`);
  startSession(req, res);
  res.json({ ok: true });
});

// Everything below needs a signed-in staff member.
const staff = express.Router();
staff.use((req, res, next) => {
  if (!signedIn(req)) throw new Fail(401, 'Sign in to continue.');
  res.set('Cache-Control', 'no-store');
  next();
});
app.use('/api/staff', staff);

staff.post('/logout', (req, res) => {
  run('DELETE FROM sessions WHERE token_hash = ?', sha(cookieOf(req)));
  res.clearCookie('sid', cookieOptions(req)).json({ ok: true });
});
staff.post('/password', (req, res) => {
  limit(`pw:${visitor(req)}`, 10, 9e5);
  const s = get('SELECT * FROM staff');
  if (!checkPassword(s, req.body?.current)) throw new Fail(403, 'Your current password is not right.');
  savePassword(s.username, goodPassword(req.body.password));
  run('DELETE FROM sessions');
  startSession(req, res);
  res.json({ ok: true });
});

staff.get('/events', (req, res) => {
  res.set({ 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache, no-transform', 'X-Accel-Buffering': 'no' });
  res.write('retry: 3000\n\n');
  streams.add(res);
  req.on('close', () => streams.delete(res));
});

// ---------- staff: orders ----------
// Kept until something changes, so any number of staff screens costs the same as one.
staff.get('/live', (req, res) => res.type('json').send(`{"now":${Date.now()},${liveBody ||= liveData()}`));
const liveData = () => JSON.stringify({
  open: getSetting('open') === '1',
  // Everything still being worked on, plus anything not paid for yet.
  orders: withItems(all("SELECT * FROM orders WHERE status != 'cancelled' AND (status != 'served' OR paid_at IS NULL) ORDER BY id")),
  calls: all('SELECT c.*, t.label FROM calls c JOIN tables t ON t.id = c.table_id WHERE done_at IS NULL ORDER BY c.id'),
}).slice(1);
const COMES_FROM = { preparing: 'new', ready: 'preparing', served: 'ready' };
staff.post('/orders/:id/status', (req, res) => {
  const to = req.body?.status, now = Date.now(), id = Number(req.params.id);
  let r;
  if (to === 'cancelled') r = run("UPDATE orders SET status = 'cancelled', updated_at = ? WHERE id = ? AND status != 'cancelled' AND paid_at IS NULL", now, id);
  else if (Object.hasOwn(COMES_FROM, to)) r = run('UPDATE orders SET status = ?, updated_at = ? WHERE id = ? AND status = ?', to, now, id, COMES_FROM[to]);
  else throw new Fail(400, 'Unknown status.');
  if (!r.changes) throw new Fail(409, 'This order was already changed on another screen.');
  notify();
  res.json({ ok: true });
});
staff.post('/pay', (req, res) => {
  // Pays exactly the orders shown on the bill, so one that arrives meanwhile stays unpaid.
  const ids = Array.isArray(req.body?.orders) ? req.body.orders.map(Number).filter(Number.isInteger) : [];
  const now = Date.now();
  tx(() => {
    for (const id of ids) {
      run("UPDATE orders SET paid_at = ? WHERE id = ? AND paid_at IS NULL AND status != 'cancelled'", now, id);
      run("UPDATE calls SET done_at = ? WHERE type = 'bill' AND done_at IS NULL AND table_id = (SELECT table_id FROM orders WHERE id = ?)", now, id);
    }
  });
  notify();
  res.json({ ok: true });
});
staff.post('/orders/:id/unpay', (req, res) => {
  run('UPDATE orders SET paid_at = NULL WHERE id = ?', Number(req.params.id));
  notify();
  res.json({ ok: true });
});
staff.post('/calls/:id/done', (req, res) => {
  run('UPDATE calls SET done_at = ? WHERE id = ?', Date.now(), Number(req.params.id));
  notify();
  res.json({ ok: true });
});
staff.post('/open', (req, res) => {
  setSetting('open', req.body?.open ? '1' : '0');
  notify();
  res.json({ ok: true });
});

staff.get('/sales', (req, res) => {
  const day = /^\d{4}-\d\d-\d\d$/.test(req.query.day) ? req.query.day : dayOf();
  res.json({
    day,
    today: dayOf(),
    orders: withItems(all('SELECT * FROM orders WHERE day = ? ORDER BY id DESC', day)),
    top: all("SELECT i.name, SUM(i.qty) AS qty, SUM(i.qty * i.price) AS total FROM order_items i JOIN orders o ON o.id = i.order_id WHERE o.day = ? AND o.status != 'cancelled' GROUP BY i.item_id, i.name ORDER BY qty DESC, total DESC LIMIT 5", day),
  });
});

// ---------- staff: menu ----------
staff.get('/menu', (req, res) => res.json(menuData()));
const okImage = (v) => v == null || v === '' || /^\/(uploads|img)\/[a-z0-9-]+\.(webp|jpg|png)$/.test(v);
function itemFrom(b) {
  const name = text(b?.name, 80), price = Math.round(Number(b?.price) * 100), cat = Number(b?.category_id);
  if (!name) throw new Fail(400, 'Enter a name for the item.');
  if (!Number.isFinite(price) || price <= 0 || price > 1e8) throw new Fail(400, 'Enter a price above 0.');
  if (!Number.isInteger(cat) || !get('SELECT 1 FROM categories WHERE id = ?', cat)) throw new Fail(400, 'Choose a category.');
  if (!okImage(b.image)) throw new Fail(400, 'That photo could not be used.');
  return [cat, name, text(b.description, 200), price, b.image || null];
}
staff.post('/items', (req, res) => {
  const r = run('INSERT INTO items (category_id, name, description, price, image, sort) VALUES (?,?,?,?,?, (SELECT COALESCE(MAX(sort),0)+1 FROM items))', ...itemFrom(req.body));
  res.status(201).json({ id: r.lastInsertRowid });
});
staff.put('/items/:id', (req, res) => {
  run('UPDATE items SET category_id=?, name=?, description=?, price=?, image=? WHERE id=?', ...itemFrom(req.body), Number(req.params.id));
  res.json({ ok: true });
});
staff.post('/items/:id/available', (req, res) => {
  run('UPDATE items SET available = ? WHERE id = ?', req.body?.available ? 1 : 0, Number(req.params.id));
  res.json({ ok: true });
});
staff.delete('/items/:id', (req, res) => {
  run('UPDATE items SET deleted = 1 WHERE id = ?', Number(req.params.id));
  res.json({ ok: true });
});
function categoryName(req) {
  const name = text(req.body?.name, 40);
  if (!name) throw new Fail(400, 'Enter a name for the category.');
  return name;
}
staff.post('/categories', (req, res) => {
  run('INSERT INTO categories (name, sort) VALUES (?, (SELECT COALESCE(MAX(sort),0)+1 FROM categories))', categoryName(req));
  res.status(201).json({ ok: true });
});
staff.put('/categories/:id', (req, res) => {
  run('UPDATE categories SET name = ? WHERE id = ?', categoryName(req), Number(req.params.id));
  res.json({ ok: true });
});
staff.delete('/categories/:id', (req, res) => {
  const id = Number(req.params.id);
  if (get('SELECT 1 FROM items WHERE category_id = ? AND deleted = 0', id)) throw new Fail(409, 'Move or delete the items in this category first.');
  tx(() => {
    run('DELETE FROM items WHERE category_id = ?', id);
    run('DELETE FROM categories WHERE id = ?', id);
  });
  res.json({ ok: true });
});
staff.post('/upload', express.raw({ type: 'image/*', limit: '5mb' }), async (req, res) => {
  const b = req.body;
  const ext = !Buffer.isBuffer(b) || b.length < 12 ? null
    : b.readUInt16BE(0) === 0xffd8 ? 'jpg'
    : b.toString('latin1', 1, 4) === 'PNG' ? 'png'
    : b.toString('latin1', 8, 12) === 'WEBP' ? 'webp' : null;
  if (!ext) throw new Fail(400, 'Choose a JPG, PNG or WebP photo.');
  const file = `${randomBytes(12).toString('hex')}.${ext}`;
  await writeFile(path.join(uploadDir, file), b);
  res.json({ url: `/uploads/${file}` });
});

// ---------- staff: tables and QR codes ----------
const baseUrl = (req) => (process.env.PUBLIC_URL || `${req.protocol}://${req.get('host')}`).replace(/\/+$/, '');
staff.get('/tables', (req, res) => {
  const base = baseUrl(req);
  const tables = all('SELECT id, label, code, pin FROM tables WHERE active = 1 ORDER BY CAST(label AS INTEGER), label');
  res.json({ base, tables: tables.map((t) => ({ ...t, url: `${base}/t/${t.code}` })) });
});
staff.get('/tables/:id/qr.svg', async (req, res) => {
  const t = get('SELECT * FROM tables WHERE id = ?', Number(req.params.id));
  if (!t) throw new Fail(404, 'Table not found.');
  res.type('svg').send(await QRCode.toString(`${baseUrl(req)}/t/${t.code}`, { type: 'svg', margin: 4, errorCorrectionLevel: 'M' }));
});
staff.post('/tables', (req, res) => {
  const label = text(req.body?.label, 12);
  if (!label) throw new Fail(400, 'Enter a table number or name.');
  if (get('SELECT 1 FROM tables WHERE label = ? COLLATE NOCASE AND active = 1', label)) throw new Fail(409, `Table ${label} already exists.`);
  run('INSERT INTO tables (label, code, pin) VALUES (?, ?, ?)', label, newCode(), newPin());
  res.status(201).json({ ok: true });
});
// New codes to type, for one table or all of them. The QR codes themselves stay the same.
staff.post('/tables/pins', (req, res) => {
  const id = req.body?.id;
  const tables = id ? all('SELECT id, pin FROM tables WHERE id = ? AND active = 1', Number(id)) : all('SELECT id, pin FROM tables WHERE active = 1');
  if (!tables.length) throw new Fail(404, 'Table not found.');
  tx(() => {
    for (const t of tables) {
      let pin = newPin();
      while (pin === t.pin) pin = newPin();
      run('UPDATE tables SET pin = ? WHERE id = ?', pin, t.id);
    }
  });
  res.json({ ok: true });
});
staff.delete('/tables/:id', (req, res) => {
  const id = Number(req.params.id);
  if (get("SELECT 1 FROM orders WHERE table_id = ? AND status != 'cancelled' AND (status != 'served' OR paid_at IS NULL)", id)) throw new Fail(409, 'This table still has an open order or an unpaid bill.');
  run('UPDATE tables SET active = 0 WHERE id = ?', id);
  res.json({ ok: true });
});

// ---------- pages ----------
const page = (f) => (req, res) => res.set('Cache-Control', 'no-cache').sendFile(path.join(root, 'public', f));
app.get('/', page('index.html'));
app.get('/t/:code', page('index.html'));
app.get('/staff', page('staff.html'));
app.use('/uploads', express.static(uploadDir, { maxAge: '30d', immutable: true }));
app.use(express.static(path.join(root, 'public'), { index: false }));
app.use('/api', () => { throw new Fail(404, 'Not found.'); });
app.use((req, res) => res.redirect('/'));
app.use((err, req, res, next) => {
  if (res.headersSent) return next(err);
  const status = err.status || 500;
  if (status >= 500) console.error(err);
  const message = err instanceof Fail ? err.message : status === 413 ? 'That file is too large.' : 'Something went wrong. Please try again.';
  res.status(status).json({ error: message, ...err.extra });
});

app.listen(PORT, () => {
  console.log(`P&A Digital is running at http://localhost:${PORT}`);
  if (!get('SELECT 1 FROM staff')) console.log(`Create the staff account: http://localhost:${PORT}/staff#setup=${setupCode}`);
});
