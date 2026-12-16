/* blob 2048 - v2 "sling & merge"
   Mechanics researched from the real game (sobosuba / Sobo Jelly):
   hold a blob at the top, drag to aim, release to launch, equal numbers merge.
   Board proportions, blob sizes and palette measured from the user's screenshot. */
(function (root) {
  'use strict';

  var VW = 100, VH = 109;          // container units (measured 750x819 screenshot)
  var WALL = 1.4;                  // inner wall thickness
  var RIM = 4;                     // top rim bar height (drawn above the container)
  var CHAM = 7;                    // 45-degree chamfer at the bottom corners
  var DANGER_Y = 21;               // "keep below" line
  var HOLDER = { x: VW / 2, y: 10.6 };
  var GRAVITY = 92;
  var REST = 0.36, FRICTION = 0.18;
  var MAX_DRAG = 32, MIN_DRAG = 2.2;
  var MIN_SPEED = 46, MAX_SPEED = 172;
  var R1 = 5.4, REXP = 0.154, MAXV = 8192;

  var COLORS = {
    1: '#e8382b', 2: '#ffe94a', 4: '#63e83f', 8: '#35d6e0', 16: '#17b98a',
    32: '#8f3fdc', 64: '#f52aa0', 128: '#f26420', 256: '#d8f52a', 512: '#28e02e',
    1024: '#4fe3ff', 2048: '#2a43f5', 4096: '#d425f4', 8192: '#f52a68'
  };
  var DARK_INK = { 2: true, 256: true, 1024: true };
  // spawn weights straight from the real game's level table
  var SPAWN = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
               2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
               2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
               8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
               16, 16, 16, 16, 16, 32, 32, 32];

  function radiusFor(v) { return R1 * Math.pow(v, REXP); }
  function valueAtLevel(n) { return Math.min(MAXV, Math.pow(2, n - 1)); }

  function makeRng(seed) {
    var s = seed >>> 0 || 12345;
    return function () {
      s ^= s << 13; s >>>= 0; s ^= s >> 17; s ^= s << 5; s >>>= 0;
      return s / 4294967296;
    };
  }

  /* ---------------------------------------------------------------- world */
  function World(opts) {
    opts = opts || {};
    this.rng = makeRng(opts.seed || (Date.now() & 0xffffff));
    this.blobs = [];
    this.nextId = 1;
    this.score = 0;
    this.best = 0;
    this.over = false;
    this.dangerTimer = 0;
    this.maxValue = 1;
    this.launches = 0;
    this.merges = 0;
    this.held = this.pickValue();
    this.next = this.pickValue();
    this.time = 0;
    this.events = [];
  }

  World.prototype.pickValue = function () {
    return SPAWN[Math.floor(this.rng() * SPAWN.length)] || 1;
  };

  World.prototype.addBlob = function (x, y, v, vx, vy) {
    var b = {
      id: this.nextId++, x: x, y: y, vx: vx || 0, vy: vy || 0,
      r: radiusFor(v), v: v, seed: this.rng() * 1000, born: this.time,
      age: 0, dead: false, sleep: 0,
      sq: 0, sqv: 0, sqAxis: -Math.PI / 2,
      pop: 0, popv: 0,
      ox: x, oy: y
    };
    this.blobs.push(b);
    if (v > this.maxValue) this.maxValue = v;
    return b;
  };

  World.prototype.holderY = function () {
    return Math.max(HOLDER.y, WALL + radiusFor(this.held) + 1.6);
  };

  World.prototype.launch = function (dx, dy) {
    if (this.over) return null;
    var len = Math.sqrt(dx * dx + dy * dy);
    var speed;
    if (len < MIN_DRAG) { dx = 0; dy = 1; len = 1; speed = MIN_SPEED * 0.9; }
    else {
      var t = Math.min(1, (len - MIN_DRAG) / (MAX_DRAG - MIN_DRAG));
      speed = MIN_SPEED + (MAX_SPEED - MIN_SPEED) * (t * t * 0.35 + t * 0.65);
    }
    var vx = dx / len * speed, vy = dy / len * speed;
    var b = this.addBlob(HOLDER.x, this.holderY(), this.held, vx, vy);
    this.launches++;
    this.held = this.next;
    this.next = this.pickValue();
    return b;
  };

  World.prototype.step = function (dt) {
    if (this.over) return;
    this.time += dt;
    var blobs = this.blobs, i, j, b;

    var K_SQ = 300, C_SQ = 8.5;
    for (i = 0; i < blobs.length; i++) {
      b = blobs[i];
      b.age += dt;
      b.ox = b.x; b.oy = b.y;
      b.vy += GRAVITY * dt;
      b.vx *= (1 - 0.55 * dt);
      b.x += b.vx * dt;
      b.y += b.vy * dt;
      b.sqv += (-K_SQ * b.sq - C_SQ * b.sqv) * dt;
      b.sq += b.sqv * dt;
      if (b.sq < -0.34) { b.sq = -0.34; if (b.sqv < 0) b.sqv = -b.sqv * 0.35; }
      if (b.sq > 0.42) { b.sq = 0.42; if (b.sqv > 0) b.sqv = -b.sqv * 0.35; }
      b.popv += (-260 * b.pop - 13 * b.popv) * dt;
      b.pop += b.popv * dt;
      if (b.pop < -0.06) { b.pop = -0.06; b.popv = 0; }
      var spd = Math.hypot(b.vx, b.vy);
      if (spd > 55 && b.sq < 0.05) b.sqAxis = Math.atan2(b.vy, b.vx);
    }

    var iters = 5;
    for (var it = 0; it < iters; it++) {
      for (i = 0; i < blobs.length; i++) {
        for (j = i + 1; j < blobs.length; j++) this.resolve(blobs[i], blobs[j], it === 0);
      }
      for (i = 0; i < blobs.length; i++) this.walls(blobs[i]);
    }

    // merges
    for (i = 0; i < blobs.length; i++) {
      var a = blobs[i];
      if (a.dead) continue;
      for (j = i + 1; j < blobs.length; j++) {
        var c = blobs[j];
        if (c.dead || c.v !== a.v) continue;
        var dist = Math.hypot(c.x - a.x, c.y - a.y);
        if (dist < a.r + c.r + 1.3) { this.merge(a, c); break; }
      }
    }

    // sleep / settle
    for (i = 0; i < blobs.length; i++) {
      b = blobs[i];
      if (b.dead) continue;
      var sp = Math.hypot(b.vx, b.vy);
      if (sp < 1.2 && b.y + b.r > VH - WALL - 0.4) b.sleep += dt; else b.sleep = 0;
      if (b.sleep > 0.5) { b.vx *= 0.5; b.vy *= 0.5; }
    }

    this.checkDanger(dt);
    this.blobs = this.blobs.filter(function (x) { return !x.dead; });
  };

  World.prototype.resolve = function (a, b, first) {
    var dx = b.x - a.x, dy = b.y - a.y;
    var d2 = dx * dx + dy * dy;
    var rsum = a.r + b.r;
    if (d2 >= rsum * rsum || d2 === 0) return;
    var d = Math.sqrt(d2);
    var overlap = rsum - d;
    var nx = dx / d, ny = dy / d;
    var ma = a.r * a.r, mb = b.r * b.r, tm = ma + mb;
    var push = overlap * 0.82;
    a.x -= nx * push * (mb / tm); a.y -= ny * push * (mb / tm);
    b.x += nx * push * (ma / tm); b.y += ny * push * (ma / tm);

    var rvx = b.vx - a.vx, rvy = b.vy - a.vy;
    var vn = rvx * nx + rvy * ny;
    if (vn < 0) {
      var e = (a.v === b.v) ? 0.06 : REST;
      var jimp = -(1 + e) * vn / (1 / ma + 1 / mb);
      a.vx -= jimp * nx / ma; a.vy -= jimp * ny / ma;
      b.vx += jimp * nx / mb; b.vy += jimp * ny / mb;
      var tvx = rvx - vn * nx, tvy = rvy - vn * ny;
      a.vx += tvx * FRICTION * (mb / tm); a.vy += tvy * FRICTION * (mb / tm);
      b.vx -= tvx * FRICTION * (ma / tm); b.vy -= tvy * FRICTION * (ma / tm);
      if (first && -vn > 26) {
        var imp = Math.min(0.30, -vn / 280);
        a.sqv += imp * 21; a.sqAxis = Math.atan2(-ny, -nx);
        b.sqv += imp * 21; b.sqAxis = Math.atan2(ny, nx);
      }
    }
  };

  World.prototype.walls = function (b) {
    var L = WALL + b.r, R = VW - WALL - b.r, F = VH - WALL - b.r;
    if (b.x < L) { b.x = L; if (b.vx < 0) { if (b.vx < -20) { b.sqv += Math.min(0.24, -b.vx / 320) * 21; b.sqAxis = 0; } b.vx = -b.vx * REST; } }
    if (b.x > R) { b.x = R; if (b.vx > 0) { if (b.vx > 20) { b.sqv += Math.min(0.24, b.vx / 320) * 21; b.sqAxis = 0; } b.vx = -b.vx * REST; } }
    if (b.y > F) { b.y = F; if (b.vy > 0) { if (b.vy > 20) { b.sqv += Math.min(0.30, b.vy / 280) * 22; b.sqAxis = Math.PI / 2; } b.vy = -b.vy * REST; } b.vx *= 0.96; }
    if (b.y < WALL + b.r) { b.y = WALL + b.r; if (b.vy < 0) { if (b.vy < -20) { b.sqv += Math.min(0.24, -b.vy / 320) * 21; b.sqAxis = Math.PI / 2; } b.vy = -b.vy * REST; } }

    // 45-degree chamfered base: two diagonal walls, inward normals
    var baseY = VH - WALL - CHAM;
    var dL = ((b.x - WALL) - (b.y - baseY)) / Math.SQRT2;
    if (dL < b.r) {
      var pushL = (b.r - dL);
      b.x += pushL * Math.SQRT1_2; b.y -= pushL * Math.SQRT1_2;
      var vnL = (b.vx * Math.SQRT1_2 - b.vy * Math.SQRT1_2);
      if (vnL < 0) {
        if (vnL < -20) { b.sqv += Math.min(0.24, -vnL / 320) * 21; b.sqAxis = Math.atan2(-Math.SQRT1_2, Math.SQRT1_2); }
        b.vx -= (1 + REST) * vnL * Math.SQRT1_2;
        b.vy += (1 + REST) * vnL * Math.SQRT1_2;
      }
    }
    var dR = (((VW - WALL) - b.x) - (b.y - baseY)) / Math.SQRT2;
    if (dR < b.r) {
      var pushR = (b.r - dR);
      b.x -= pushR * Math.SQRT1_2; b.y -= pushR * Math.SQRT1_2;
      var vnR = (-b.vx * Math.SQRT1_2 - b.vy * Math.SQRT1_2);
      if (vnR < 0) {
        if (vnR < -20) { b.sqv += Math.min(0.24, -vnR / 320) * 21; b.sqAxis = Math.atan2(-Math.SQRT1_2, -Math.SQRT1_2); }
        b.vx += (1 + REST) * vnR * Math.SQRT1_2;
        b.vy += (1 + REST) * vnR * Math.SQRT1_2;
      }
    }
  };

  World.prototype.merge = function (a, b) {
    var nv = Math.min(MAXV, a.v * 2);
    var ma = a.r * a.r, mb = b.r * b.r, tm = ma + mb;
    var cx = (a.x * ma + b.x * mb) / tm, cy = (a.y * ma + b.y * mb) / tm;
    var vx = (a.vx * ma + b.vx * mb) / tm, vy = (a.vy * ma + b.vy * mb) / tm;
    a.dead = true; b.dead = true;
    this.merges++;
    var nb = this.addBlob(cx, cy, nv, vx * 0.35, vy * 0.35);
    nb.popv = 3.4; nb.pop = 0;
    nb.sq = 0.26; nb.sqv = -7; nb.sqAxis = this.rng() * Math.PI;
    if (nv >= 128) this.shake = Math.min(1, (this.shake || 0) + 0.55);
    this.score += nv;
    this.events.push({ type: 'merge', v: nv, x: cx, y: cy, value: nv, r: nb.r });
    if (nv >= 64 && nv > this.bestMilestone) {
      this.bestMilestone = nv;
      this.events.push({ type: 'milestone', v: nv });
    }
    return nb;
  };

  World.prototype.checkDanger = function (dt) {
    var high = false, i, b;
    for (i = 0; i < this.blobs.length; i++) {
      b = this.blobs[i];
      if (b.dead) continue;
      if (b.y - b.r < DANGER_Y) { high = true; break; }
    }
    if (high) {
      this.dangerTimer += dt;
      if (this.dangerTimer > 1.6) { this.over = true; this.events.push({ type: 'gameover' }); }
    } else {
      this.dangerTimer = Math.max(0, this.dangerTimer - dt * 1.8);
    }
  };

  World.prototype.dangerLevel = function () { return Math.min(1, this.dangerTimer / 1.6); };

  World.prototype.settleReport = function () {
    var n = 0;
    for (var i = 0; i < this.blobs.length; i++) if (Math.hypot(this.blobs[i].vx, this.blobs[i].vy) < 3) n++;
    return { count: this.blobs.length, settled: n, score: this.score, max: this.maxValue };
  };

  World.prototype.highestBlobTop = function () {
    var top = VH;
    for (var i = 0; i < this.blobs.length; i++) top = Math.min(top, this.blobs[i].y - this.blobs[i].r);
    return top;
  };

  var api = {
    World: World, radiusFor: radiusFor, valueAtLevel: valueAtLevel,
    COLORS: COLORS, DARK_INK: DARK_INK, SPAWN: SPAWN,
    VW: VW, VH: VH, HOLDER: HOLDER, DANGER_Y: DANGER_Y,
    MIN_DRAG: MIN_DRAG, MAX_DRAG: MAX_DRAG, MIN_SPEED: MIN_SPEED, MAX_SPEED: MAX_SPEED
  };
  root.Blob2048 = api;

  if (typeof document === 'undefined') return;

  /* ------------------------------------------------------------- render */
  var T = 0;
  var SEAM = 0.15;      // dark seam between two touching blobs
  var ROUND = 0.85;     // corner rounding radius of the packed shape

  function clipHalf(pts, cx, cy, nx, ny, d) {
    var out = [], i, a, b, da, db, t, n = pts.length;
    if (n < 3) return pts;
    for (i = 0; i < n; i++) {
      a = pts[i]; b = pts[(i + 1) % n];
      da = (a[0] - cx) * nx + (a[1] - cy) * ny - d;
      db = (b[0] - cx) * nx + (b[1] - cy) * ny - d;
      if (da <= 0) out.push(a);
      if ((da < 0 && db > 0) || (da > 0 && db < 0)) {
        t = da / (da - db);
        out.push([a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t]);
      }
    }
    return out;
  }

  function blobShape(b, i, blobs, rp) {
    var N = 20, pts = [], k, t;
    var along = 1 - b.sq * 0.56, across = 1 + b.sq * 0.64;
    var ca = Math.cos(b.sqAxis), sa = Math.sin(b.sqAxis);
    var r = b.r * (1 + b.pop * 0.22);
    var cx = rp ? rp.x : b.x, cy = rp ? rp.y : b.y;
    for (k = 0; k < N; k++) {
      t = k / N * Math.PI * 2;
      var wob = 1 + 0.016 * Math.sin(3 * t + b.seed) + 0.010 * Math.sin(5 * t + b.seed * 1.7)
                  + 0.005 * Math.sin(4 * t + b.seed * 2.3 + T * 1.6);
      var px = Math.cos(t) * r * wob, py = Math.sin(t) * r * wob;
      var qx = px * along, qy = py * across;
      pts.push([cx + qx * ca - qy * sa, cy + qx * sa + qy * ca]);
    }
    if (blobs && rp) {
      for (var j = 0; j < blobs.length; j++) {
        if (j === i) continue;
        var o = blobs[j], op = rp[j] || o;
        var dx = op.x - cx, dy = op.y - cy;
        var d = Math.hypot(dx, dy);
        if (d < 0.01 || d > (b.r + o.r) * 1.75) continue;
        var cut = (d * d + b.r * b.r - o.r * o.r) / (2 * d) - SEAM;
        cut = Math.min(cut, d - o.r * 0.6);
        if (cut <= 0.25) continue;
        pts = clipHalf(pts, cx, cy, dx / d, dy / d, cut);
        if (pts.length < 3) return [];
      }
    }
    var ins = ROUND * 0.8, baseY = VH - WALL - CHAM;
    pts = clipHalf(pts, cx, cy, -1, 0, -(WALL + ins) - (cx * -1));
    pts = clipHalf(pts, cx, cy, 1, 0, (VW - WALL - ins) - cx);
    pts = clipHalf(pts, cx, cy, 0, -1, cy - (WALL + ins));
    pts = clipHalf(pts, cx, cy, 0, 1, (VH - WALL - ins) - cy);
    var n1x = -Math.SQRT1_2, n1y = Math.SQRT1_2;
    pts = clipHalf(pts, cx, cy, n1x, n1y, ((baseY - WALL) * Math.SQRT1_2 - ins) - (cx * n1x + cy * n1y));
    var n2x = Math.SQRT1_2, n2y = Math.SQRT1_2;
    pts = clipHalf(pts, cx, cy, n2x, n2y, (((VW - WALL) + baseY) * Math.SQRT1_2 - ins) - (cx * n2x + cy * n2y));
    return pts;
  }

  function drawShape(g, pts, fill) {
    if (!pts || pts.length < 3) return;
    g.beginPath();
    g.moveTo(pts[0][0], pts[0][1]);
    for (var i = 1; i < pts.length; i++) g.lineTo(pts[i][0], pts[i][1]);
    g.closePath();
    g.lineJoin = 'round'; g.lineCap = 'round'; g.miterLimit = 2;
    g.lineWidth = ROUND * 2 + 0.20;
    g.strokeStyle = 'rgba(4,3,6,0.96)';
    g.stroke();
    g.lineWidth = ROUND * 2;
    g.strokeStyle = fill;
    g.stroke();
    g.fillStyle = fill;
    g.fill();
  }

  function drawBlob(g, b, i, blobs, rp, now) {
    var pts = blobShape(b, i, blobs, rp);
    if (pts.length < 3) return;
    var fill = COLORS[b.v] || '#888';
    drawShape(g, pts, fill);
    var cx = rp ? rp.x : b.x, cy = rp ? rp.y : b.y;
    g.save();
    g.beginPath();
    g.ellipse(cx - b.r * 0.26, cy - b.r * 0.32, b.r * 0.30, b.r * 0.18, -0.6, 0, Math.PI * 2);
    g.fillStyle = 'rgba(255,255,255,0.20)';
    g.fill();
    g.restore();
    var label = String(b.v);
    var fs = b.r * (label.length <= 1 ? 1.30 : label.length === 2 ? 1.12 : label.length === 3 ? 0.86 : 0.66);
    g.save();
    g.translate(cx, cy + b.r * 0.02);
    g.font = '800 ' + fs.toFixed(2) + 'px "Baloo Bhaijaan 2","Cairo",system-ui,sans-serif';
    g.textAlign = 'center'; g.textBaseline = 'middle';
    g.fillStyle = (b.v === 2048 || b.v === 4096) ? 'rgba(255,255,255,0.95)' : 'rgba(14,8,20,0.90)';
    g.fillText(label, 0, 0);
    g.restore();
  }

  function containerPath(g, inset) {
    var i = inset || 0, r = 2.6 + i, c = CHAM + i;
    g.beginPath();
    g.moveTo(i + r, i);
    g.lineTo(VW - i - r, i);
    g.quadraticCurveTo(VW - i, i, VW - i, i + r);
    g.lineTo(VW - i, VH - i - c);
    g.lineTo(VW - i - c, VH - i);
    g.lineTo(i + c, VH - i);
    g.lineTo(i, VH - i - c);
    g.lineTo(i, i + r);
    g.quadraticCurveTo(i, i, i + r, i);
    g.closePath();
  }

  function drawBoard(g) {
    g.clearRect(-1, -RIM - 1, VW + 2, VH + RIM + 2);
    // top rim bar (the clamp the blob hangs from)
    g.save();
    g.fillStyle = '#34342e';
    g.beginPath();
    g.roundRect ? g.roundRect(-1.2, 0.1, VW + 2.4, 2.6, 1.3) : g.rect(-1.2, 0.1, VW + 2.4, 2.6);
    g.fill();
    g.restore();
    // container body
    var grad = g.createLinearGradient(0, 0, 0, VH);
    grad.addColorStop(0, '#000000');
    grad.addColorStop(1, '#07070a');
    containerPath(g, 0);
    g.fillStyle = grad;
    g.fill();
    g.lineWidth = 1.5;
    g.strokeStyle = '#2f2f2a';
    g.stroke();
  }

  function drawDanger(g, danger) {
    var a = 0.16 + danger * 0.5;
    g.save();
    g.setLineDash([2.6, 2.2]);
    g.lineWidth = 0.45;
    g.strokeStyle = 'rgba(255,86,86,' + a.toFixed(3) + ')';
    g.beginPath();
    g.moveTo(WALL + 1.2, DANGER_Y);
    g.lineTo(VW - WALL - 1.2, DANGER_Y);
    g.stroke();
    g.restore();
  }

  function drawHolderRing(g) {
    var y = -RIM * 0.55;
    g.save();
    g.beginPath();
    g.arc(HOLDER.x, y, 2.2, 0, Math.PI * 2);
    g.fillStyle = '#5a5a60';
    g.fill();
    g.lineWidth = 0.5;
    g.strokeStyle = '#3a3a34';
    g.stroke();
    g.beginPath();
    g.arc(HOLDER.x, y, 0.95, 0, Math.PI * 2);
    g.fillStyle = '#ffffff';
    g.fill();
    g.restore();
  }

  function drawHolder(g, world, now, aim) {
    var v = world.held;
    var hy = world.holderY();
    var b = { x: HOLDER.x, y: hy, r: radiusFor(v), v: v, seed: 7.3, vx: 0, vy: 0, sq: 0, sqAxis: 0, pop: 0 };
    if (aim) {
      var dx = aim.x - HOLDER.x, dy = aim.y - hy, len = Math.hypot(dx, dy);
      if (len > 2) {
        b.sqAxis = Math.atan2(dy, dx);
        b.sq = -Math.min(0.55, (len - MIN_DRAG) / (MAX_DRAG - MIN_DRAG)) * 0.34;
      }
    }
    drawBlob(g, b, -1, null, { x: b.x, y: b.y }, now);
  }

  function insideContainer(x, y, m) {
    m = m || 0;
    if (x < WALL + m || x > VW - WALL - m) return false;
    if (y < WALL + m || y > VH - WALL - m) return false;
    var baseY = VH - WALL - CHAM;
    if (y > baseY) {
      if ((x - WALL) - (y - baseY) < m * Math.SQRT2) return false;
      if (((VW - WALL) - x) - (y - baseY) < m * Math.SQRT2) return false;
    }
    return true;
  }

  function drawAim(g, ax, ay, world) {
    var hy = world.holderY();
    var dx = ax - HOLDER.x, dy = ay - hy;
    var len = Math.hypot(dx, dy);
    if (len < MIN_DRAG) return;
    var t = Math.min(1, (len - MIN_DRAG) / (MAX_DRAG - MIN_DRAG));
    var speed = MIN_SPEED + (MAX_SPEED - MIN_SPEED) * (t * t * 0.35 + t * 0.65);
    var nx = dx / len, ny = dy / len;
    // rubber band, clamped so it never draws outside the container
    var bx = ax, by = ay;
    if (!insideContainer(bx, by, 0.8)) {
      var k = 1;
      while (k > 0.02 && !insideContainer(HOLDER.x + (ax - HOLDER.x) * k, hy + (ay - hy) * k, 0.8)) k -= 0.04;
      bx = HOLDER.x + (ax - HOLDER.x) * k;
      by = hy + (ay - hy) * k;
    }
    g.save();
    g.setLineDash([1.8, 1.6]);
    g.lineWidth = 0.5;
    g.strokeStyle = 'rgba(255,255,255,0.42)';
    g.beginPath();
    g.moveTo(HOLDER.x, hy);
    g.lineTo(bx, by);
    g.stroke();
    g.restore();
    // predicted arc: stops the moment it leaves the container
    var px = HOLDER.x, py = hy, vx = nx * speed, vy = ny * speed, dt = 0.045;
    g.save();
    for (var i = 0; i < 26; i++) {
      vy += GRAVITY * dt; px += vx * dt; py += vy * dt;
      if (!insideContainer(px, py, 0.7)) break;
      if (i % 2 === 0) {
        g.beginPath();
        g.arc(px, py, 0.55 + 0.5 * (1 - i / 26), 0, Math.PI * 2);
        g.fillStyle = 'rgba(255,255,255,' + (0.55 * (1 - i / 30)).toFixed(3) + ')';
        g.fill();
      }
    }
    g.restore();
    // power arrow at the blob
    if (!insideContainer(HOLDER.x + nx * (radiusFor(world.held) + 8), hy + ny * (radiusFor(world.held) + 8), 0.4)) return;
    g.save();
    g.translate(HOLDER.x, hy);
    g.rotate(Math.atan2(ny, nx));
    g.beginPath();
    g.moveTo(radiusFor(world.held) + 1.2, 0);
    g.lineTo(radiusFor(world.held) + 5.5, 0);
    g.lineWidth = 0.9;
    g.strokeStyle = 'rgba(255,255,255,0.85)';
    g.stroke();
    g.beginPath();
    g.moveTo(radiusFor(world.held) + 7.2, 0);
    g.lineTo(radiusFor(world.held) + 4.4, -1.5);
    g.lineTo(radiusFor(world.held) + 4.4, 1.5);
    g.closePath();
    g.fillStyle = 'rgba(255,255,255,0.9)';
    g.fill();
    g.restore();
  }

  /* --------------------------------------------------------------- boot */
  function boot() {
    var canvas = document.getElementById('board');
    if (!canvas) return;
    var ctx = canvas.getContext('2d');
    var dpr = Math.min(3, window.devicePixelRatio || 1);
    var cssW = 0, cssH = 0, scale = 1;

    function fit() {
      var wrapEl = document.querySelector('.wrap') || document.body;
      var hud = document.querySelector('.hud');
      var bar = document.querySelector('.bar');
      var hint = document.getElementById('tiphint');
      var used = (hud ? hud.offsetHeight : 0) + (bar ? bar.offsetHeight : 0) + (hint ? hint.offsetHeight : 0) + 52;
      var stageEl = document.getElementById('stage');
      var availW = (stageEl ? stageEl.clientWidth : wrapEl.clientWidth) - 8;
      var availH = Math.max(180, window.innerHeight - used);
      var ratio = VW / (VH + RIM);
      cssW = availW; cssH = cssW / ratio;
      if (cssH > availH) { cssH = availH; cssW = cssH * ratio; }
      canvas.style.width = cssW + 'px';
      canvas.style.height = cssH + 'px';
      canvas.width = Math.round(cssW * dpr);
      canvas.height = Math.round(cssH * dpr);
      scale = canvas.width / VW;
    }
    fit();
    window.addEventListener('resize', fit);

    var world = new World({ seed: (Date.now() & 0xffffff) });
    try { world.best = parseInt(localStorage.getItem('blob2048.best') || '0', 10) || 0; } catch (e) {}
    var stored = 0;
    try { stored = parseInt(localStorage.getItem('blob2048.best') || '0', 10) || 0; } catch (e) {}
    world.best = Math.max(world.best, stored);

    var elScore = document.getElementById('score');
    var elBest = document.getElementById('best');
    var elNext = document.getElementById('next');
    var elBiggest = document.getElementById('biggest');
    var elOver = document.getElementById('over');
    var elOverScore = document.getElementById('over-score');
    var elOverBest = document.getElementById('over-best');
    var elIntro = document.getElementById('intro');
    var elToast = document.getElementById('toast');
    var elParticles = [];
    var elDrops = [];

    var state = 'intro';
    var aim = null;
    var last = performance.now();
    var acc = 0;
    var muted = false;
    try { muted = localStorage.getItem('blob2048.muted') === '1'; } catch (e) {}

    function setHud() {
      if (elScore) elScore.textContent = String(world.score);
      if (elBest) elBest.textContent = String(Math.max(world.best, world.score));
      if (elNext) {
        elNext.textContent = String(world.next);
        elNext.style.color = COLORS[world.next] || '#fff';
      }
      if (elBiggest) elBiggest.textContent = String(world.maxValue);
    }
    setHud();

    function toast(text) {
      if (!elToast) return;
      elToast.textContent = text;
      elToast.classList.add('show');
      clearTimeout(toast._t);
      toast._t = setTimeout(function () { elToast.classList.remove('show'); }, 1600);
    }

    var actx = null;
    function beep(freq, dur, type, gain) {
      if (muted) return;
      try {
        if (!actx) actx = new (window.AudioContext || window.webkitAudioContext)();
        var o = actx.createOscillator(), g = actx.createGain();
        o.type = type || 'sine'; o.frequency.value = freq;
        g.gain.setValueAtTime(0.0001, actx.currentTime);
        g.gain.exponentialRampToValueAtTime(gain || 0.06, actx.currentTime + 0.01);
        g.gain.exponentialRampToValueAtTime(0.0001, actx.currentTime + dur);
        o.connect(g); g.connect(actx.destination);
        o.start(); o.stop(actx.currentTime + dur + 0.02);
      } catch (e) {}
    }

    function toUnits(e) {
      var r = canvas.getBoundingClientRect();
      return {
        x: (e.clientX - r.left) / r.width * VW,
        y: (e.clientY - r.top) / r.height * VH
      };
    }

    function begin(e) {
      if (state !== 'playing') return;
      var p = toUnits(e);
      aim = { x: p.x, y: p.y };
      canvas.setPointerCapture && canvas.setPointerCapture(e.pointerId);
      e.preventDefault();
    }
    function move(e) {
      if (!aim || state !== 'playing') return;
      var p = toUnits(e);
      aim.x = p.x; aim.y = p.y;
      e.preventDefault();
    }
    function end(e) {
      if (!aim || state !== 'playing') return;
      var p = toUnits(e);
      var dx = p.x - HOLDER.x, dy = p.y - world.holderY();
      if (dy < 2 && Math.abs(dx) < 3) { aim = null; return; }
      var b = world.launch(dx, dy);
      if (b) {
        beep(240 + Math.min(300, Math.hypot(dx, dy) * 6), 0.09, 'triangle', 0.05);
        setHud();
      }
      aim = null;
      e.preventDefault();
    }

    canvas.addEventListener('pointerdown', begin);
    canvas.addEventListener('pointermove', move);
    canvas.addEventListener('pointerup', end);
    canvas.addEventListener('pointercancel', function () { aim = null; });
    canvas.addEventListener('contextmenu', function (e) { e.preventDefault(); });

    function startGame() {
      world = new World({ seed: (Date.now() & 0xffffff) });
      world.best = stored;
      state = 'playing';
      aim = null;
      if (elIntro) elIntro.classList.remove('show');
      if (elPaused) elPaused.classList.remove('show');
      if (btnPause) btnPause.textContent = 'توقف';
      if (elOver) elOver.classList.remove('show');
      setHud();
      last = performance.now();
    }

    var btnStart = document.getElementById('btn-start');
    if (btnStart) btnStart.addEventListener('click', startGame);
    var btnAgain = document.getElementById('btn-again');
    if (btnAgain) btnAgain.addEventListener('click', startGame);

    var btnPause = document.getElementById('btn-pause');
    var elPaused = document.getElementById('paused');
    if (btnPause) btnPause.addEventListener('click', function () {
      if (state === 'playing') { state = 'paused'; if (elPaused) elPaused.classList.add('show'); btnPause.textContent = 'استمرار'; }
      else if (state === 'paused') { state = 'playing'; if (elPaused) elPaused.classList.remove('show'); btnPause.textContent = 'توقف'; last = performance.now(); }
    });

    var btnMute = document.getElementById('btn-mute');
    function paintMute() {
      if (!btnMute) return;
      btnMute.textContent = muted ? 'الصوت: مقفول' : 'الصوت: شغال';
      btnMute.setAttribute('aria-pressed', muted ? 'false' : 'true');
    }
    paintMute();
    if (btnMute) btnMute.addEventListener('click', function () {
      muted = !muted;
      try { localStorage.setItem('blob2048.muted', muted ? '1' : '0'); } catch (e) {}
      paintMute();
    });

    function loop(now) {
      var dt = Math.min(0.05, (now - last) / 1000);
      last = now;
      if (state === 'playing') {
        acc += dt;
        var fixed = 1 / 120;
        var guard = 0;
        while (acc >= fixed && guard++ < 8) { world.step(fixed); acc -= fixed; }
        var evs = world.events;
        world.events = [];
        for (var i = 0; i < evs.length; i++) {
          if (evs[i].type === 'merge') {
            var lvl = Math.round(Math.log2(evs[i].v));
            var NOTES = [523.25, 587.33, 659.25, 783.99, 880.00, 1046.50, 1174.66, 1318.51, 1567.98, 1760];
            beep(NOTES[Math.min(NOTES.length - 1, lvl - 2)] * 0.5, 0.13, 'sine', 0.05);
            beep(NOTES[Math.min(NOTES.length - 1, lvl - 2)], 0.10, 'triangle', 0.035);
            elParticles.push({ x: evs[i].x, y: evs[i].y, r: radiusFor(evs[i].v), t: 0 });
            // little jelly droplets
            var col = COLORS[evs[i].v] || '#fff';
            for (var dq = 0; dq < 6; dq++) {
              var ang2 = (dq / 6) * Math.PI * 2 + Math.random() * 0.5;
              var spd2 = 22 + Math.random() * 46;
              elDrops.push({ x: evs[i].x, y: evs[i].y, vx: Math.cos(ang2) * spd2, vy: Math.sin(ang2) * spd2 - 20, r: 0.45 + Math.random() * 0.55, t: 0, c: col });
            }
          } else if (evs[i].type === 'milestone') {
            toast('وصلت ' + evs[i].v + '!');
            beep(660, 0.16, 'triangle', 0.07);
          } else if (evs[i].type === 'gameover') {
            state = 'over';
            world.best = Math.max(world.best, world.score);
            try { localStorage.setItem('blob2048.best', String(world.best)); } catch (e) {}
            stored = world.best;
            if (elOverScore) elOverScore.textContent = String(world.score);
            if (elOverBest) elOverBest.textContent = String(world.maxValue);
            if (elOver) elOver.classList.add('show');
            beep(150, 0.35, 'sawtooth', 0.07);
          }
        }
        setHud();
      }

      T += dt;
      // sub-step interpolation so motion is smooth at any refresh rate
      var alpha = state === 'playing' ? Math.min(1, acc / (1 / 120)) : 1;
      var rp = [], bi;
      for (bi = 0; bi < world.blobs.length; bi++) {
        var bb = world.blobs[bi];
        rp.push({ x: bb.ox + (bb.x - bb.ox) * alpha, y: bb.oy + (bb.y - bb.oy) * alpha });
      }
      // screen shake, only after big merges
      var shk = world.shake || 0;
      if (shk > 0) { world.shake = Math.max(0, shk - dt * 2.2); shk = world.shake; }
      var shx = (Math.random() - 0.5) * shk * 1.7 * scale;
      var shy = (Math.random() - 0.5) * shk * 1.7 * scale;

      ctx.setTransform(scale, 0, 0, scale, shx, RIM * scale + shy);
      drawBoard(ctx);
      if (state === 'playing') drawHolderRing(ctx);
      drawDanger(ctx, world.dangerLevel());
      ctx.save();
      containerPath(ctx, 0.2);
      ctx.clip();
      for (bi = 0; bi < world.blobs.length; bi++) drawBlob(ctx, world.blobs[bi], bi, world.blobs, rp[bi], now);
      for (var di = elDrops.length - 1; di >= 0; di--) {
        var dr = elDrops[di];
        dr.t += dt;
        if (dr.t > 0.7) { elDrops.splice(di, 1); continue; }
        dr.vy += 90 * dt;
        dr.x += dr.vx * dt; dr.y += dr.vy * dt;
        ctx.beginPath();
        ctx.arc(dr.x, dr.y, dr.r * (1 - dr.t / 0.9), 0, Math.PI * 2);
        ctx.fillStyle = dr.c;
        ctx.globalAlpha = Math.max(0, 1 - dr.t / 0.7) * 0.85;
        ctx.fill();
        ctx.globalAlpha = 1;
      }
      for (var pi = elParticles.length - 1; pi >= 0; pi--) {
        var p = elParticles[pi];
        p.t += dt;
        var k = p.t / 0.45;
        if (k >= 1) { elParticles.splice(pi, 1); continue; }
        ctx.beginPath();
        ctx.arc(p.x, p.y, p.r * (1 + k * 0.9), 0, Math.PI * 2);
        ctx.strokeStyle = 'rgba(255,255,255,' + (0.45 * (1 - k)).toFixed(3) + ')';
        ctx.lineWidth = 0.6;
        ctx.stroke();
      }
      if (state === 'playing') {
        drawHolder(ctx, world, now, aim);
        if (aim) drawAim(ctx, aim.x, aim.y, world);
      }
      ctx.restore();
      requestAnimationFrame(loop);
    }
    requestAnimationFrame(loop);

    // debug/test hook
    root.__blob = {
      world: function () { return world; }, start: startGame, state: function () { return state; },
      launch: function (dx, dy) { var b = world.launch(dx, dy); setHud(); return !!b; },
      ff: function (sec) { var n = Math.round(sec * 120); for (var i = 0; i < n; i++) world.step(1 / 120); setHud(); },
      shape: function (i) {
        var b = world.blobs[i];
        return blobShape(b, i, world.blobs, { x: b.x, y: b.y });
      },
      freeze: function (on) { state = on ? 'paused' : 'playing'; last = performance.now(); },
      hud: function () { return { score: world.score, best: world.best, next: world.next, held: world.held, max: world.maxValue, blobs: world.blobs.length, over: world.over, state: state }; }
    };
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot);
  else boot();

})(typeof window !== 'undefined' ? window : globalThis);
