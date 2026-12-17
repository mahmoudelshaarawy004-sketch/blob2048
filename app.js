/* blob 2048 - v2 "sling & merge"
   Mechanics researched from the real game (sobosuba / Sobo Jelly):
   hold a blob at the top, drag to aim, release to launch, equal numbers merge.
   Board proportions, blob sizes and palette measured from the user's screenshot. */
(function (root) {
  'use strict';

  var VW = 100, VH = 113;
  var WALL = 4;
  var RIM = 4;
  var CHAM = 7;
  var FLOOR = 108;
  var DANGER_Y = 22.2;
  var HOLDER = { x: VW / 2, y: 11.4 };
  var MAX_DRAG = 24, MIN_DRAG = 3, MIN_SPEED = 96, MAX_SPEED = 260;
  var MAXV = 8192;
  var LEVELS = [
    { level: 1, value: 1, radius: 6, mass: 1, score: 1, weight: 30, color: '#ff3b3f' },
    { level: 2, value: 2, radius: 7.5, mass: 1.5, score: 2, weight: 26, color: '#ffe43b' },
    { level: 3, value: 4, radius: 9.1, mass: 2.2, score: 4, weight: 20, color: '#4aff36' },
    { level: 4, value: 8, radius: 10.9, mass: 3.2, score: 8, weight: 12, color: '#39efd0' },
    { level: 5, value: 16, radius: 13, mass: 4.8, score: 16, weight: 7, color: '#3b86f4' },
    { level: 6, value: 32, radius: 15.5, mass: 7, score: 32, weight: 3, color: '#9138ed' },
    { level: 7, value: 64, radius: 18.5, mass: 10, score: 64, weight: 1.5, color: '#ff35b4' },
    { level: 8, value: 128, radius: 22, mass: 14, score: 128, weight: 0.5, color: '#ff743b' },
    { level: 9, value: 256, radius: 24.5, mass: 18.5, score: 256, weight: 0, color: '#c9ff38' },
    { level: 10, value: 512, radius: 27, mass: 24, score: 512, weight: 0, color: '#4aff36' },
    { level: 11, value: 1024, radius: 30, mass: 31, score: 1024, weight: 0, color: '#6c46e8' },
    { level: 12, value: 2048, radius: 33, mass: 39, score: 2048, weight: 0, color: '#2a43f5' },
    { level: 13, value: 4096, radius: 36, mass: 48, score: 4096, weight: 0, color: '#d425f4' },
    { level: 14, value: 8192, radius: 39, mass: 58, score: 8192, weight: 0, color: '#f52a68' }
  ];
  var TUNE = {
    perimeterCount: 16, particleRadiusRatio: 0.28, coreRadiusRatio: 1.05, centerMassRatio: 0.12,
    edgeStiffness: 0.595, bendStiffness: 0.405, radialStiffness: 0.17, crossStiffness: 0.052,
    damping: 0.045, pressureAcceleration: 355, pressureDeadZone: 0.011, maxPressureError: 0.74,
    friction: 0.32, frictionStatic: 0.42, frictionAir: 0.001, restitution: 0.11
  };
  var COLORS = {};
  for (var _i = 0; _i < LEVELS.length; _i++) COLORS[LEVELS[_i].value] = LEVELS[_i].color;
  function levelFor(v) {
    for (var i = 0; i < LEVELS.length; i++) if (LEVELS[i].value === v) return LEVELS[i];
    return LEVELS[0];
  }
  function radiusFor(v) { return levelFor(v).radius; }
  function valueAtLevel(n) { return LEVELS[Math.max(0, Math.min(LEVELS.length - 1, n - 1))].value; }

  function makeRng(seed) {
    var s = seed >>> 0 || 12345;
    return function () {
      s ^= s << 13; s >>>= 0; s ^= s >> 17; s ^= s << 5; s >>>= 0;
      return s / 4294967296;
    };
  }

  /* ---------------------------------------------- world (sobosuba numbers) */
  var M = null;
  try { if (typeof window !== 'undefined' && window.Matter) M = window.Matter; } catch (e) {}
  if (!M) { try { if (typeof require === 'function') M = require('./matter.min.js'); } catch (e2) {} }

  function powerCurve(t) {
    var KF = [[0, 0], [0.18, 0.1], [0.5, 0.5], [0.8, 0.84], [1, 1]];
    for (var i = 1; i < KF.length; i++) {
      if (t > KF[i][0]) continue;
      var a = KF[i - 1][0], b = KF[i][0], u = (t - a) / Math.max(1e-4, b - a);
      var s = u * u * (3 - 2 * u);
      return KF[i - 1][1] + (KF[i][1] - KF[i - 1][1]) * s;
    }
    return 1;
  }

  function World(opts) {
    opts = opts || {};
    this.rng = makeRng(opts.seed || (Date.now() & 0xffffff));
    this.blobs = []; this.nextId = 1; this.score = 0; this.best = 0;
    this.over = false; this.dangerTimer = 0; this.maxValue = 1;
    this.launches = 0; this.merges = 0; this.time = 0; this.acc = 0;
    this.events = []; this.shake = 0;
    this.held = this.pickValue(); this.next = this.pickValue();

    var engine = M.Engine.create();
    engine.gravity.x = 0; engine.gravity.y = 1; engine.gravity.scale = 0.001;
    engine.positionIterations = 6; engine.velocityIterations = 4; engine.constraintIterations = 2;
    this.engine = engine; this.mw = engine.world;

    var T = 200, IN = WALL, FL = FLOOR;
    var wo = { isStatic: true, friction: TUNE.friction, frictionStatic: TUNE.frictionStatic,
               restitution: TUNE.restitution, collisionFilter: { category: 2, mask: 0xFFFFFFFF } };
    var walls = [
      M.Bodies.rectangle(VW / 2, IN - T / 2, VW + 2 * T, T, wo),
      M.Bodies.rectangle(VW / 2, FL + T / 2, VW + 2 * T, T, wo),
      M.Bodies.rectangle(IN - T / 2, FL / 2, T, FL + T, wo),
      M.Bodies.rectangle(VW - IN + T / 2, FL / 2, T, FL + T, wo)
    ];
    var k = Math.SQRT1_2, baseY = FL - CHAM, CT = 40, CW = 70;
    var midL = { x: (IN + IN + CHAM) / 2, y: (baseY + FL) / 2 };
    walls.push(M.Bodies.rectangle(midL.x - CT / 2 * k, midL.y - CT / 2 * k, CW, CT, Object.assign({}, wo, { angle: Math.PI / 4 })));
    var midR = { x: (VW - IN - CHAM + VW - IN) / 2, y: (baseY + FL) / 2 };
    walls.push(M.Bodies.rectangle(midR.x + CT / 2 * k, midR.y - CT / 2 * k, CW, CT, Object.assign({}, wo, { angle: -Math.PI / 4 })));
    M.Composite.add(this.mw, walls);
  }

  World.prototype.pickValue = function () {
    var total = 0, i;
    for (i = 0; i < LEVELS.length; i++) total += LEVELS[i].weight;
    var r = this.rng() * total;
    for (i = 0; i < LEVELS.length; i++) { r -= LEVELS[i].weight; if (r <= 0) return LEVELS[i].value; }
    return 1;
  };

  World.prototype.addBlob = function (x, y, v, vx, vy) {
    var lv = levelFor(v), r = lv.radius;
    var id = this.nextId++, group = -id, n = TUNE.perimeterCount;
    var prof0 = r <= 11.2 ? 0.17 : 0.18;
    var pr = r * prof0;
    var parts = [], i, a;
    var po = { collisionFilter: { group: group, category: 1, mask: 0xFFFFFFFF },
               friction: TUNE.friction, frictionStatic: TUNE.frictionStatic,
               frictionAir: TUNE.frictionAir, restitution: TUNE.restitution,
               density: 0.001, slop: 0.05 };
    for (i = 0; i < n; i++) {
      a = i / n * Math.PI * 2;
      var p = M.Bodies.circle(x + Math.cos(a) * r, y + Math.sin(a) * r, pr, po);
      M.Body.setVelocity(p, { x: (vx || 0) / 60, y: (vy || 0) / 60 });
      parts.push(p);
    }
    var core = M.Bodies.circle(x, y, r * (r <= 11.2 ? 0.72 : 0.62), {
      collisionFilter: { group: group, category: 4, mask: 0xFFFFFFFF },
      friction: TUNE.friction, frictionStatic: TUNE.frictionStatic,
      frictionAir: TUNE.frictionAir, restitution: TUNE.restitution, density: 0.001, slop: 0.05 });
    var coreM = lv.mass * TUNE.centerMassRatio, partM = (lv.mass - coreM) / n;
    M.Body.setMass(core, coreM);
    for (i = 0; i < n; i++) M.Body.setMass(parts[i], partM);

    // the original's two soft-body tunings: Xr for the smallest blobs, Gd for the rest
    var prof = r <= 11.2
      ? { pr: 0.17, core: 0.72, e: 0.95, b: 0.80, ra: 0.42, cr: 0.10 }
      : { pr: 0.18, core: 0.62, e: 0.595, b: 0.405, ra: 0.17, cr: 0.052 };
    var cons = [], chord = 2 * r * Math.sin(Math.PI / n), chord2 = 2 * r * Math.sin(2 * Math.PI / n);
    for (i = 0; i < n; i++) {
      cons.push(M.Constraint.create({ bodyA: parts[i], bodyB: parts[(i + 1) % n], length: chord, stiffness: prof.e, damping: TUNE.damping }));
      cons.push(M.Constraint.create({ bodyA: parts[i], bodyB: parts[(i + 2) % n], length: chord2, stiffness: prof.b, damping: TUNE.damping }));
      cons.push(M.Constraint.create({ bodyA: core, bodyB: parts[i], length: r, stiffness: prof.ra, damping: TUNE.damping }));
      if (i < n / 2) cons.push(M.Constraint.create({ bodyA: parts[i], bodyB: parts[(i + n / 2) % n], length: 2 * r, stiffness: prof.cr, damping: TUNE.damping }));
    }
    M.Composite.add(this.mw, parts);
    M.Composite.add(this.mw, core);
    M.Composite.add(this.mw, cons);

    var b = { id: id, v: v, level: lv.level, r: r, r0: r, n: n, parts: parts, center: core, cons: cons,
              x: x, y: y, ox: x, oy: y, age: 0, dead: false, pop: 0, popv: 0, r0: r, chordRest: chord,
      area0: 0.5 * n * r * r * Math.sin(2 * Math.PI / n) };
    this.blobs.push(b);
    if (v > this.maxValue) this.maxValue = v;
    return b;
  };

  World.prototype.holderY = function () { return Math.max(HOLDER.y, WALL + radiusFor(this.held) + 1.5); };

  World.prototype.launch = function (dx, dy) {
    if (this.over) return null;
    var s = Math.sqrt(dx * dx + dy * dy), vx, vy;
    if (s < MIN_DRAG) { vx = 0; vy = MIN_SPEED; }
    else {
      var o = Math.max(0, Math.min(1, (Math.min(MAX_DRAG, s) - MIN_DRAG) / (MAX_DRAG - MIN_DRAG)));
      var p = powerCurve(o);
      var sp = (MIN_SPEED + (MAX_SPEED - MIN_SPEED) * p) * (dy < 0 ? 0.78 : 1);
      vx = dx / s * sp; vy = dy / s * sp;
    }
    var b = this.addBlob(HOLDER.x, this.holderY(), this.held, vx, vy);
    this.launches++;
    this.held = this.next; this.next = this.pickValue();
    return b;
  };

  World.prototype.removeBlob = function (b) {
    M.Composite.remove(this.mw, b.parts);
    M.Composite.remove(this.mw, b.center);
    for (var i = 0; i < b.cons.length; i++) M.Composite.remove(this.mw, b.cons[i]);
    b.dead = true;
  };

  World.prototype.refresh = function (b) {
    var n = b.parts.length, i, p, sx = 0, sy = 0;
    for (i = 0; i < n; i++) { p = b.parts[i].position; sx += p.x; sy += p.y; }
    b.ox = b.x; b.oy = b.y;
    b.x = sx / n; b.y = sy / n;
    // fan triangulation about the centre: always positive, never cancels
    // when the outline folds over itself (a signed shoelace sum would read ~0)
    var A = 0;
    for (i = 0; i < n; i++) {
      var q1 = b.parts[i].position, q2 = b.parts[(i + 1) % n].position;
      A += Math.abs((q1.x - b.x) * (q2.y - b.y) - (q2.x - b.x) * (q1.y - b.y)) * 0.5;
    }
    b.r = Math.sqrt(A / Math.PI) || b.r0;
    b.drawK = Math.min(1.45, Math.max(1, (b.r0 * 0.86) / Math.max(0.01, b.r)));
    if (!b.pts) b.pts = [];
    for (i = 0; i < n; i++) {
      p = b.parts[i].position;
      if (!b.pts[i]) b.pts[i] = { x: 0, y: 0 };
      b.pts[i].x = p.x; b.pts[i].y = p.y;
    }
    b.popv += (-260 * b.pop - 13 * b.popv) / 60;
    b.pop += b.popv / 60;
    if (b.pop < -0.06) { b.pop = -0.06; b.popv = 0; }
  };

  // move a whole blob (particles + core) without changing its shape
  World.prototype.translate = function (b, dx, dy) {
    var i;
    for (i = 0; i < b.parts.length; i++) {
      var p = b.parts[i];
      M.Body.setPosition(p, { x: p.position.x + dx, y: p.position.y + dy });
    }
    M.Body.setPosition(b.center, { x: b.center.position.x + dx, y: b.center.position.y + dy });
    b.x += dx; b.y += dy;
  };

  // a merged blob is born on top of its neighbours: push bodies apart so nothing nests
  World.prototype.separate = function () {
    var bs = this.blobs, n = bs.length, it, i, j;
    for (it = 0; it < 3; it++) {
      for (i = 0; i < n; i++) {
        var A = bs[i];
        if (A.dead) continue;
        for (j = i + 1; j < n; j++) {
          var B = bs[j];
          if (B.dead) continue;
          var dx = B.x - A.x, dy = B.y - A.y, d = Math.hypot(dx, dy) || 0.0001;
          var want = (A.r + B.r) * 0.86;
          if (d >= want) continue;
          var push = (want - d) * 0.25, ux = dx / d, uy = dy / d;
          this.translate(A, -ux * push, -uy * push);
          this.translate(B, ux * push, uy * push);
        }
      }
    }
  };

  // keeps the shape from tearing: hard container clamp, edge-length limit, area restore
  World.prototype.repair = function (b) {
    var n = b.parts.length, i, p, pr = b.parts[0].circleRadius;
    for (i = 0; i < n; i++) {
      p = b.parts[i];
      var v = p.velocity, sp = Math.hypot(v.x, v.y);
      if (sp > 12) M.Body.setVelocity(p, { x: v.x / sp * 12, y: v.y / sp * 12 });
    }
    // keep the whole body inside the box by moving it, never by squashing its points
    var minX = 1e9, maxX = -1e9, minY = 1e9, maxY = -1e9;
    for (i = 0; i < n; i++) {
      p = b.parts[i].position;
      if (p.x < minX) minX = p.x; if (p.x > maxX) maxX = p.x;
      if (p.y < minY) minY = p.y; if (p.y > maxY) maxY = p.y;
    }
    var dx = 0, dy = 0;
    if (minX < WALL + pr) dx = (WALL + pr) - minX;
    if (maxX + dx > VW - WALL - pr) dx = (VW - WALL - pr) - maxX;
    if (minY < WALL + pr) dy = (WALL + pr) - minY;
    if (maxY + dy > FLOOR - pr) dy = (FLOOR - pr) - maxY;
    if (dx || dy) this.translate(b, dx, dy);
    this.refresh(b);
  };

  World.prototype.pressure = function (b) {
    var A = 0, n = b.parts.length, i, p, q, sx = 0, sy = 0;
    for (i = 0; i < n; i++) {
      p = b.parts[i].position; q = b.parts[(i + 1) % n].position;
      A += p.x * q.y - q.x * p.y; sx += p.x; sy += p.y;
    }
    A = Math.abs(A) * 0.5;
    var cx = sx / n, cy = sy / n;
    var target = b.area0 * (1 + b.pop * 0.30);
    var err = (target - A) / target;
    if (err <= TUNE.pressureDeadZone) return;
    // bounded positional pressure: cannot explode, always restores the area
    var move = Math.min(TUNE.maxPressureError, err) * 0.88;
    for (i = 0; i < n; i++) {
      p = b.parts[i];
      var dx = p.position.x - cx, dy = p.position.y - cy;
      var d = Math.hypot(dx, dy) || 0.001;
      M.Body.translate(p, { x: dx / d * move, y: dy / d * move });
    }
  };

  World.prototype.step = function (dt) {
    if (this.over) return;
    this.time += dt; this.acc += dt;
    var guard = 0;
    while (this.acc >= 1 / 60 && guard++ < 4) {
      var i, j;
      for (i = 0; i < this.blobs.length; i++) this.pressure(this.blobs[i]);
      M.Engine.update(this.engine, 1000 / 60);
      this.acc -= 1 / 60;
      this.separate();
      for (i = 0; i < this.blobs.length; i++) this.repair(this.blobs[i]);
      if (this.pendingRebuild && this.pendingRebuild.length) {
        var pr = this.pendingRebuild; this.pendingRebuild = [];
        for (i = 0; i < pr.length; i++) {
          var rb = pr[i];
          if (rb.dead) continue;
          var rx2 = rb.x, ry2 = rb.y, rv = rb.v;
          this.removeBlob(rb);
          this.addBlob(rx2, ry2, rv);
        }
        this.blobs = this.blobs.filter(function (x) { return !x.dead; });
      }
      for (i = 0; i < this.blobs.length; i++) {
        var a = this.blobs[i];
        if (a.dead) continue;
        for (j = i + 1; j < this.blobs.length; j++) {
          var c = this.blobs[j];
          if (c.dead || c.v !== a.v) continue;
          var dd = Math.hypot(c.x - a.x, c.y - a.y);
          if (dd < (a.r + c.r) * 0.96) { this.merge(a, c); break; }
        }
      }
      this.blobs = this.blobs.filter(function (x) { return !x.dead; });
      this.checkDanger(1 / 60);
    }
  };

  World.prototype.merge = function (a, b) {
    var nv = Math.min(MAXV, a.v * 2);
    var ma = a.r * a.r, mb = b.r * b.r, tm = ma + mb;
    var cx = (a.x * ma + b.x * mb) / tm, cy = (a.y * ma + b.y * mb) / tm;
    var va = a.center.velocity, vb = b.center.velocity;
    var vx = (va.x * ma + vb.x * mb) / tm * 60, vy = (va.y * ma + vb.y * mb) / tm * 60;
    this.removeBlob(a); this.removeBlob(b);
    this.merges++;
    var nb = this.addBlob(cx, cy, nv, vx * 0.25, vy * 0.25);
    nb.popv = 3.0; nb.pop = 0;
    this.score += nv;
    this.events.push({ type: 'merge', v: nv, x: cx, y: cy, value: nv, r: nb.r });
    if (nv >= 128) this.shake = Math.min(1, (this.shake || 0) + 0.55);
    if (nv >= 64 && nv > (this.bestMilestone || 0)) {
      this.bestMilestone = nv;
      this.events.push({ type: 'milestone', v: nv });
    }
    return nb;
  };

  World.prototype.checkDanger = function (dt) {
    var high = false, i, k, b, p;
    for (i = 0; i < this.blobs.length; i++) {
      b = this.blobs[i];
      if (b.dead) continue;
      for (k = 0; k < b.parts.length; k++) {
        p = b.parts[k];
        if (p.position.y - p.circleRadius < DANGER_Y) { high = true; break; }
      }
      if (high) break;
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
    for (var i = 0; i < this.blobs.length; i++) {
      var v = this.blobs[i].center.velocity;
      if (Math.hypot(v.x, v.y) * 60 < 3) n++;
    }
    return { count: this.blobs.length, settled: n, score: this.score, max: this.maxValue };
  };

  World.prototype.highestBlobTop = function () {
    var top = VH;
    for (var i = 0; i < this.blobs.length; i++) top = Math.min(top, this.blobs[i].y - this.blobs[i].r);
    return top;
  };

  var api = {
    World: World, radiusFor: radiusFor, valueAtLevel: valueAtLevel,
    COLORS: COLORS, LEVELS: LEVELS,
    VW: VW, VH: VH, HOLDER: HOLDER, DANGER_Y: DANGER_Y,
    MIN_DRAG: MIN_DRAG, MAX_DRAG: MAX_DRAG, MIN_SPEED: MIN_SPEED, MAX_SPEED: MAX_SPEED
  };
  root.Blob2048 = api;

  if (typeof document === 'undefined') return;

  /* ------------------------------------------------------------- render */
  var T = 0;
  var SEAM = 0.15;      // dark seam between two touching blobs
  var ROUND = 0.85;     // corner rounding radius of the packed shape

  function bodyPath(g, b, alpha) {
    var pts = b.pts, n = pts.length, i;
    var k = b.drawK || 1, bx = b.x, by = b.y;
    var ox = (b.ox - b.x) * (1 - alpha), oy = (b.oy - b.y) * (1 - alpha);
    var p0 = pts[0];
    g.beginPath();
    g.moveTo(bx + (p0.x - bx) * k + ox, by + (p0.y - by) * k + oy);
    for (i = 0; i < n; i++) {
      var a = pts[(i - 1 + n) % n], p1 = pts[i], p2 = pts[(i + 1) % n], p3 = pts[(i + 2) % n];
      var c1x = p1.x + (p2.x - a.x) / 6, c1y = p1.y + (p2.y - a.y) / 6;
      var c2x = p2.x - (p3.x - p1.x) / 6, c2y = p2.y - (p3.y - p1.y) / 6;
      g.bezierCurveTo(bx + (c1x - bx) * k + ox, by + (c1y - by) * k + oy,
                      bx + (c2x - bx) * k + ox, by + (c2y - by) * k + oy,
                      bx + (p2.x - bx) * k + ox, by + (p2.y - by) * k + oy);
    }
    g.closePath();
  }

  function drawBlob(g, b, alpha, now) {
    var fill = COLORS[b.v] || '#888';
    // fill the spline path and close any fold in it with a same-colour stroke:
    // no second shape, so nothing can stick out past the outline
    bodyPath(g, b, alpha);
    g.fillStyle = fill;
    g.fill();
    g.lineWidth = 0.30;
    g.lineJoin = 'round';
    g.strokeStyle = 'rgba(4,3,6,0.92)';
    g.stroke();
    g.save();
    bodyPath(g, b, alpha);
    g.clip();
    g.beginPath();
    g.ellipse(b.x - b.r * 0.28, b.y - b.r * 0.34, b.r * 0.36, b.r * 0.20, -0.6, 0, Math.PI * 2);
    g.fillStyle = 'rgba(255,255,255,0.17)';
    g.fill();
    g.restore();
    var label = String(b.v);
    var fs = b.r * (label.length <= 1 ? 1.30 : label.length === 2 ? 1.12 : label.length === 3 ? 0.86 : 0.66);
    g.save();
    g.translate(b.x, b.y + b.r * 0.02);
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
    var v = world.held, hy = world.holderY(), r = radiusFor(v);
    var n = Math.max(12, Math.min(20, Math.round(11 + r * 0.9)));
    var pts = [], i;
    for (i = 0; i < n; i++) {
      var a = i / n * Math.PI * 2;
      pts.push({ x: HOLDER.x + Math.cos(a) * r, y: hy + Math.sin(a) * r });
    }
    if (aim) {
      var dx = aim.x - HOLDER.x, dy = aim.y - hy, len = Math.hypot(dx, dy);
      if (len > 2) {
        var st = Math.min(0.5, (len - MIN_DRAG) / (MAX_DRAG - MIN_DRAG)) * 0.28;
        var ang = Math.atan2(dy, dx), ca = Math.cos(ang), sa = Math.sin(ang);
        for (i = 0; i < n; i++) {
          var qx = pts[i].x - HOLDER.x, qy = pts[i].y - hy;
          var lx = qx * ca + qy * sa, ly = -qx * sa + qy * ca;
          lx *= (1 + st); ly *= (1 - st * 0.62);
          pts[i].x = HOLDER.x + lx * ca - ly * sa;
          pts[i].y = hy + lx * sa + ly * ca;
        }
      }
    }
    drawBlob(g, { v: v, r: r, pts: pts, x: HOLDER.x, y: hy, ox: HOLDER.x, oy: hy }, 1, now);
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
      for (bi = 0; bi < world.blobs.length; bi++) drawBlob(ctx, world.blobs[bi], alpha, now);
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
        return b.pts.map(function (p) { return [+p.x.toFixed(2), +p.y.toFixed(2)]; });
      },
      freeze: function (on) { state = on ? 'paused' : 'playing'; last = performance.now(); },
      hud: function () { return { score: world.score, best: world.best, next: world.next, held: world.held, max: world.maxValue, blobs: world.blobs.length, over: world.over, state: state }; }
    };
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot);
  else boot();

})(typeof window !== 'undefined' ? window : globalThis);
