/**
 * COSMOS SIMULATION ENGINE v2.0
 * Core Physics Execution & Render Pipeline Script
 */
(function() {
  "use strict";

  // System Scalar & Orbital Physics Constants
  const AU_KM = 149597870.7;
  const SUN_GM_KM3S2 = 132712440018; 
  const DEG_TO_RAD = Math.PI / 180;
  const GALACTIC_X_OFFSET = -320000; 
  const SUN_CONFIG = { radiusKm: 696340, temp: '5500°C', rotDays: 25.05 };
  const REFERENCE_JUPITER_RADIUS_KM = 69911;
  const TARGET_VIS_RADIUS_JUPITER = 6.0;
  const DIST_UNITS_PER_KM = TARGET_VIS_RADIUS_JUPITER / REFERENCE_JUPITER_RADIUS_KM;
  const SUN_VISUAL_RADIUS = 10.5;

  const PLANET_CONFIGS = [
    { id:'mercury', name:'Mercury', a:0.38710, e:0.20563, inc:7.005,  node:48.331,  peri:29.124,  M0:174.796, period:87.969,   rot:58.646,  tilt:0.034,  radiusKm:2439.7, temp:'167°C', color:0x8e8e93, rough:0.9 },
    { id:'venus',   name:'Venus',   a:0.72333, e:0.00677, inc:3.395,  node:76.680,  peri:54.884,  M0:50.115,  period:224.701,  rot:-243.025,tilt:177.3, radiusKm:6051.8, temp:'464°C', color:0xe3bb87, rough:0.8 },
    { id:'earth',   name:'Earth',   a:1.00000, e:0.01671, inc:0.000,  node:-11.2606,peri:114.207, M0:358.617, period:365.256,  rot:0.99727, tilt:23.44,  radiusKm:6371.0, temp:'15°C',  color:0x2b82c9, rough:0.4,
      moons:[{name:'Moon', radiusKm:1737.4, a:384400, period:27.32, color:0x999999}] },
    { id:'mars',    name:'Mars',    a:1.52371, e:0.09339, inc:1.850,  node:49.558,  peri:286.502, M0:19.373,  period:686.980,  rot:1.02596, tilt:25.19,  radiusKm:3389.5, temp:'-65°C', color:0xc15c3d, rough:0.85,
      moons:[{name:'Phobos', radiusKm:11.3, a:9376, period:0.319, color:0x777777},{name:'Deimos', radiusKm:6.2, a:23463, period:1.263, color:0x666666}] },
    { id:'jupiter', name:'Jupiter', a:5.20260, e:0.04849, inc:1.303,  node:100.464, peri:273.867, M0:20.020,  period:4332.589, rot:0.41354, tilt:3.13,   radiusKm:69911,  temp:'-110°C', color:0xcca37a, rough:0.5, isGas:true,
      moons:[{name:'Io', radiusKm:1821, a:421700, period:1.769, color:0xd1b846},{name:'Europa', radiusKm:1560, a:671034, period:3.551, color:0xbfae8f},{name:'Ganymede', radiusKm:2634, a:1070412, period:7.155, color:0x9c9183},{name:'Callisto', radiusKm:2410, a:1882709, period:16.69, color:0x7d7367}] },
    { id:'saturn',  name:'Saturn',  a:9.53707, e:0.05415, inc:2.485,  node:113.665, peri:339.392, M0:317.020, period:10759.22, rot:0.44401, tilt:26.73,  radiusKm:58232,  temp:'-140°C', color:0xe0cb96, rough:0.6, isGas:true, hasRings:true, ringIn:1.25, ringOut:2.35 },
    { id:'uranus',  name:'Uranus',  a:19.1913, e:0.04717, inc:0.772,  node:74.006,  peri:96.998,  M0:142.238, period:30688.5,  rot:-0.71833,tilt:97.77,  radiusKm:25362,  temp:'-195°C', color:0xa1dad7, rough:0.5, isGas:true, hasRings:true, ringIn:1.4, ringOut:1.9 },
    { id:'neptune', name:'Neptune', a:30.0690, e:0.00859, inc:1.770,  node:131.784, peri:273.187, M0:256.228, period:60182.0,  rot:0.67130, tilt:28.32,  radiusKm:24622,  temp:'-200°C', color:0x4b70dd, rough:0.5, isGas:true }
  ];

  // Engine Dynamic States
  let useTrueDistances = true;
  let runSimulation = true;
  let speedSliderFactor = 0;
  let drawHUDLabels = false;
  let totalEpochDays = (Date.now() - Date.UTC(2000, 0, 1, 12, 0, 0)) / 86400000;
  let lastFrameTimeStamp = performance.now();

  let activeTrackingTarget = null;
  let kinematicTransitionActive = false;
  let trackingLerpProgress = 0;
  
  const camLerpStartPos = new THREE.Vector3();
  const camLerpEndPos = new THREE.Vector3();
  const targetLerpEndPos = new THREE.Vector3();

  const VIS_SCALE_TRUE = 70;
  const VIS_SCALE_COMPRESSED = 16;
  const registry = [];
  const gasGiantUniforms = [];

  // DOM Node Selectors
  const canvas = document.getElementById('scene-canvas');
  const labelLayer = document.getElementById('labelLayer');
  const speedSlider = document.getElementById('speedSlider');
  const speedDisplay = document.getElementById('speedDisplay');
  const dateDisplay = document.getElementById('dateDisplay');
  const bodyListEl = document.getElementById('bodyList');
  const playBtn = document.getElementById('playBtn');
  const infoPanel = document.getElementById('infoPanel');
  const toggleDashBtn = document.getElementById('toggleDash');

  // Math Conversion Utility Closures
  function getRadiusVectorDistance(auVal) {
    return useTrueDistances ? (auVal * VIS_SCALE_TRUE) : (16 + Math.pow(auVal, 0.55) * VIS_SCALE_COMPRESSED);
  }
  function getVisualRadius(km) { return Math.max(0.08, km * DIST_UNITS_PER_KM); }

  /* ---------------- TRANSLATIONAL EXPLICIT KEPLER VECTOR SOLVER ---------------- */
  function solveKeplerianEquation(M, e) {
    M = ((M % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI);
    let E = e < 0.8 ? M : Math.PI;
    for (let i = 0; i < 10; i++) {
      const deltaE = (E - e * Math.sin(E) - M) / (1.0 - e * Math.cos(E));
      E -= deltaE;
      if (Math.abs(deltaE) < 1e-7) break;
    }
    return E;
  }

  function calculateOrbitalState(body, totalDays) {
    const meanMotion = (2 * Math.PI) / body.period;
    const M = (body.M0 * DEG_TO_RAD) + (meanMotion * totalDays);
    const E = solveKeplerianEquation(M, body.e);
    const rAU = body.a * (1.0 - body.e * Math.cos(E));
    const trueAnomaly = 2.0 * Math.atan2(Math.sqrt(1.0 + body.e) * Math.sin(E / 2.0), Math.sqrt(1.0 - body.e) * Math.cos(E / 2.0));
    return { rAU, trueAnomaly };
  }

  function getInstantaneousVelocity(rAU, aAU) {
    return Math.sqrt(SUN_GM_KM3S2 * ((2.0 / (rAU * AU_KM)) - (1.0 / (aAU * AU_KM))));
  }

  /* ---------------- NOISE EXTENSION SHADER BLOCKS ---------------- */
  const GLSL_NOISE_FUNCTIONS = `
    float hash(vec2 p) { return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5453123); }
    float noise(vec2 p) {
      vec2 i = floor(p); vec2 f = fract(p);
      vec2 u = f*f*(3.0-2.0*f);
      return mix(mix(hash(i + vec2(0.0,0.0)), hash(i + vec2(1.0,0.0)), u.x),
                 mix(hash(i + vec2(0.0,1.0)), hash(i + vec2(1.0,1.0)), u.x), u.y);
    }
    float fbm(vec2 p) {
      float v = 0.0; float a = 0.5;
      for (int i = 0; i < 4; i++) { v += a * noise(p); p *= 2.0; a *= 0.5; }
      return v;
    }
  `;

  const SunShader = {
    vertex: `
      varying vec2 vUv;
      varying vec3 vNormal;
      void main() {
        vUv = uv;
        vNormal = normalize(normalMatrix * normal);
        gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0);
      }
    `,
    fragment: `
      uniform float uTime;
      varying vec2 vUv;
      varying vec3 vNormal;
      ${GLSL_NOISE_FUNCTIONS}
      void main() {
        float n = fbm(vUv * 12.0 + vec2(uTime * 0.15, uTime * 0.05));
        vec3 base = mix(vec3(1.0, 0.25, 0.0), vec3(1.0, 0.82, 0.1), n);
        float rim = pow(1.0 - max(dot(vNormal, vec3(0.0, 0.0, 1.0)), 0.0), 3.0);
        gl_FragColor = vec4(base + (vec3(1.0, 0.5, 0.1) * rim * 1.5), 1.0);
      }
    `
  };

  const GasGiantShader = {
    vertex: `
      varying vec2 vUv;
      varying vec3 vWorldNormal;
      varying vec3 vWorldPos;
      void main() {
        vUv = uv;
        vWorldNormal = normalize((modelMatrix * vec4(normal, 0.0)).xyz);
        vec4 wp = modelMatrix * vec4(position, 1.0);
        vWorldPos = wp.xyz;
        gl_Position = projectionMatrix * viewMatrix * wp;
      }
    `,
    fragment: `
      uniform float uTime;
      uniform vec3 uColor;
      uniform vec3 uSunPos;
      varying vec2 vUv;
      varying vec3 vWorldNormal;
      varying vec3 vWorldPos;
      ${GLSL_NOISE_FUNCTIONS}
      void main() {
        float n = fbm(vUv * vec2(3.0, 24.0) + vec2(uTime * 0.1, 0.0));
        float bands = sin((vUv.y + n * 0.08) * 32.0);
        vec3 col = mix(uColor * 0.55, uColor * 1.4, bands * 0.5 + 0.5);
        vec3 lightDir = normalize(uSunPos - vWorldPos);
        float diff = max(dot(vWorldNormal, lightDir), 0.0);
        gl_FragColor = vec4(col * (diff + 0.015), 1.0);
      }
    `
  };

  /* ---------------- GRAPHICS ECOSYSTEM INITIALIZATION ---------------- */
  const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: false, logarithmicDepthBuffer: true });
  renderer.setPixelRatio(Math.min(window.devicePixelRatio, 2));
  renderer.setSize(window.innerWidth, window.innerHeight);
  renderer.toneMapping = THREE.ACESFilmicToneMapping;
  renderer.toneMappingExposure = 1.1;

  const scene = new THREE.Scene();
  const camera = new THREE.PerspectiveCamera(45, window.innerWidth / window.innerHeight, 0.05, 100000000);
  camera.position.set(0, 350, 650);

  const controls = new THREE.OrbitControls(camera, renderer.domElement);
  controls.enableDamping = true;
  controls.dampingFactor = 0.05;
  controls.minDistance = 1.5;
  controls.maxDistance = 60000000;

  const sunLight = new THREE.PointLight(0xfffaed, 3.5, 0, 0.5);
  const spaceFrameGroup = new THREE.Group();
  scene.add(spaceFrameGroup);
  spaceFrameGroup.add(sunLight);

  /* ---------------- MATERIAL MATRIX DESIGN LABS ---------------- */
  function buildStellarTexture(hexColor) {
    const size = 128;
    const c = document.createElement('canvas'); c.width = size; c.height = size;
    const ctx = c.getContext('2d');
    const base = new THREE.Color(hexColor);
    ctx.fillStyle = `#${base.getHexString()}`;
    ctx.fillRect(0, 0, size, size);
    
    let s = 4221;
    function pseudoRandom() { s = (s * 9301 + 49297) % 233280; return s / 233280; }
    
    for (let i = 0; i < 60; i++) {
      const shift = (pseudoRandom() - 0.5) * 0.25;
      const variant = base.clone().offsetHSL(0, 0, shift);
      ctx.fillStyle = `rgba(${variant.r*255|0}, ${variant.g*255|0}, ${variant.b*255|0}, ${0.1 + pseudoRandom()*0.3})`;
      ctx.beginPath();
      ctx.arc(pseudoRandom()*size, pseudoRandom()*size, 1 + pseudoRandom()*8, 0, Math.PI*2);
      ctx.fill();
    }
    return new THREE.CanvasTexture(c);
  }

  function buildRingTexture(hexColor) {
    const w = 256, h = 4;
    const c = document.createElement('canvas'); c.width = w; c.height = h;
    const ctx = c.getContext('2d');
    const base = new THREE.Color(hexColor);
    let s = 9912;
    for (let x = 0; x < w; x++) {
      s = (s * 9301 + 49297) % 233280;
      const factor = s / 233280;
      const col = base.clone().offsetHSL(0, -0.2, (factor - 0.5) * 0.4);
      ctx.fillStyle = `rgba(${col.r*255|0}, ${col.g*255|0}, ${col.b*255|0}, ${0.15 + factor*0.7})`;
      ctx.fillRect(x, 0, 1, h);
    }
    return new THREE.CanvasTexture(c);
  }

  /* ---------------- STRUCTURAL COSMIC BUILDERS ---------------- */
  function createMilkyWay() {
    const arms = 4, starsPerArm = 20000, coreStars = 15000, totalStars = (arms * starsPerArm) + coreStars;
    const positions = new Float32Array(totalStars * 3), colors = new Float32Array(totalStars * 3);
    let pIdx = 0, cIdx = 0;
    
    for (let i = 0; i < coreStars; i++) {
      const r = Math.pow(Math.random(), 2.0) * 8000;
      const theta = Math.random() * Math.PI * 2;
      positions[pIdx++] = r * Math.cos(theta);
      positions[pIdx++] = (Math.random() - 0.5) * 2200 * (1.0 - (r / 8000));
      positions[pIdx++] = r * Math.sin(theta);
      colors[cIdx++] = 1.0; colors[cIdx++] = 0.85 - (r / 12000); colors[cIdx++] = 0.55;
    }
    for (let a = 0; a < arms; a++) {
      const armOffset = (a / arms) * Math.PI * 2;
      for (let i = 0; i < starsPerArm; i++) {
        const t = Math.random(), r = 4000 + t * 46000;
        const theta = (t * 5.2) + armOffset + ((Math.random() - 0.5) * (0.35 / (t + 0.1)));
        positions[pIdx++] = r * Math.cos(theta);
        positions[pIdx++] = (Math.random() - 0.5) * 1600 * (1.0 - t);
        positions[pIdx++] = r * Math.sin(theta);
        if (Math.random() > 0.82) {
          colors[cIdx++] = 0.15; colors[cIdx++] = 0.08; colors[cIdx++] = 0.05;
        } else {
          colors[cIdx++] = 0.65 + (t * 0.35); colors[cIdx++] = 0.75 + (t * 0.15); colors[cIdx++] = 0.95;
        }
      }
    }
    const geo = new THREE.BufferGeometry();
    geo.setAttribute('position', new THREE.BufferAttribute(positions, 3));
    geo.setAttribute('color', new THREE.BufferAttribute(colors, 3));
    return new THREE.Points(geo, new THREE.PointsMaterial({
      size: 28.0, vertexColors: true, transparent: true, opacity: 0.6,
      blending: THREE.AdditiveBlending, depthWrite: false, sizeAttenuation: true
    }));
  }

  function generateOrbitConicGeometry(config) {
    const points = [];
    const w = config.peri * DEG_TO_RAD, inc = config.inc * DEG_TO_RAD, node = config.node * DEG_TO_RAD;
    for (let i = 0; i <= 200; i++) {
      const E = (i / 200) * Math.PI * 2;
      const rAU = config.a * (1.0 - config.e * Math.cos(E));
      const trueAnomaly = 2.0 * Math.atan2(Math.sqrt(1.0 + config.e) * Math.sin(E / 2.0), Math.sqrt(1.0 - config.e) * Math.cos(E / 2.0));
      const visualRadiusVec = getRadiusVectorDistance(rAU);
      const planeAngle = trueAnomaly + w;
      const xPlane = visualRadiusVec * Math.cos(planeAngle), zPlane = visualRadiusVec * Math.sin(planeAngle);
      const xNode = xPlane * Math.cos(node) - zPlane * Math.sin(node) * Math.cos(inc);
      const yNode = zPlane * Math.sin(inc);
      const zNode = xPlane * Math.sin(node) + zPlane * Math.cos(node) * Math.cos(inc);
      points.push(new THREE.Vector3(xNode, yNode, zNode));
    }
    return new THREE.BufferGeometry().setFromPoints(points);
  }

  /* ---------------- PIPELINE ENVIRONMENT SETUP ---------------- */
  const galaxyClusterGroup = new THREE.Group();
  galaxyClusterGroup.position.set(GALACTIC_X_OFFSET, 0, 0);
  scene.add(galaxyClusterGroup);

  const galaxyMesh = createMilkyWay();
  galaxyClusterGroup.add(galaxyMesh);

  const canvasCore = document.createElement('canvas'); canvasCore.width = 128; canvasCore.height = 128;
  const coreCtx = canvasCore.getContext('2d');
  const radGrad = coreCtx.createRadialGradient(64, 64, 0, 64, 64, 64);
  radGrad.addColorStop(0, 'rgba(255, 235, 190, 1.0)');
  radGrad.addColorStop(0.2, 'rgba(255, 190, 110, 0.4)');
  radGrad.addColorStop(1, 'rgba(0,0,0,0)');
  coreCtx.fillStyle = radGrad; coreCtx.fillRect(0,0,128,128);

  const galaxyCoreSprite = new THREE.Sprite(new THREE.SpriteMaterial({
    map: new THREE.CanvasTexture(canvasCore), blending: THREE.AdditiveBlending, depthWrite: false
  }));
  galaxyCoreSprite.scale.set(16000, 9000, 1);
  galaxyClusterGroup.add(galaxyCoreSprite);

  const galaxyLabel = document.createElement('div');
  galaxyLabel.className = 'body-label'; galaxyLabel.textContent = 'Milky Way Galaxy';
  labelLayer.appendChild(galaxyLabel);

  registry.push({
    data: { id: 'milkyway', name: 'Milky Way', type: 'Barred Spiral Galaxy', isGalaxy: true },
    mesh: galaxyCoreSprite, hitMesh: new THREE.Mesh(new THREE.SphereGeometry(3000, 8, 8), new THREE.MeshBasicMaterial({ visible: false })),
    group: galaxyClusterGroup, moons: [], labelEl: galaxyLabel, radius: 45000, localDays: 0
  });
  registry[0].group.add(registry[0].hitMesh);

  // Background Far Starfields
  const bgCount = 12000, bgPositions = new Float32Array(bgCount * 3);
  for (let i = 0; i < bgCount; i++) {
    const r = 2000000 + Math.random() * 2000000, theta = Math.random() * Math.PI * 2, phi = Math.acos((Math.random() * 2.0) - 1.0);
    bgPositions[i*3] = r * Math.sin(phi) * Math.cos(theta) + GALACTIC_X_OFFSET;
    bgPositions[i*3+1] = r * Math.sin(phi) * Math.sin(theta);
    bgPositions[i*3+2] = r * Math.cos(phi);
  }
  const bgGeo = new THREE.BufferGeometry(); bgGeo.setAttribute('position', new THREE.BufferAttribute(bgPositions, 3));
  scene.add(new THREE.Points(bgGeo, new THREE.PointsMaterial({ size: 15.0, color: 0xffffff, transparent: true, opacity: 0.4, sizeAttenuation: true })));

  // Center Solar Assembly
  const sunGroup = new THREE.Group();
  const sunShaderMat = new THREE.ShaderMaterial({ vertexShader: SunShader.vertex, fragmentShader: SunShader.fragment, uniforms: { uTime: { value: 0.0 } } });
  const sunMesh = new THREE.Mesh(new THREE.SphereGeometry(SUN_VISUAL_RADIUS, 48, 48), sunShaderMat);
  sunGroup.add(sunMesh);

  const sunLabel = document.createElement('div'); sunLabel.className = 'body-label'; sunLabel.textContent = 'Sun';
  labelLayer.appendChild(sunLabel);

  registry.push({
    data: { id: 'sun', name: 'Sun', type: 'Stellar Body (G2V)', isSun: true, radiusKm: SUN_CONFIG.radiusKm, temp: SUN_CONFIG.temp, period: 1, a: 0 },
    mesh: sunMesh, hitMesh: new THREE.Mesh(new THREE.SphereGeometry(SUN_VISUAL_RADIUS * 1.4, 8, 8), new THREE.MeshBasicMaterial({ visible: false })),
    group: sunGroup, moons: [], labelEl: sunLabel, radius: SUN_VISUAL_RADIUS, localDays: 0
  });
  sunGroup.add(registry[registry.length-1].hitMesh);
  spaceFrameGroup.add(sunGroup);

  // System Planics Deployment
  const orbitLinesGroup = new THREE.Group();
  orbitLinesGroup.visible = false;
  spaceFrameGroup.add(orbitLinesGroup);

  PLANET_CONFIGS.forEach(p => {
    const pGroup = new THREE.Group();
    const radius = getVisualRadius(p.radiusKm);
    let pMat;
    
    if (p.isGas) {
      const u = { uTime: { value: 0.0 }, uColor: { value: new THREE.Color(p.color) }, uSunPos: { value: new THREE.Vector3() } };
      gasGiantUniforms.push(u);
      pMat = new THREE.ShaderMaterial({ vertexShader: GasGiantShader.vertex, fragmentShader: GasGiantShader.fragment, uniforms: u });
    } else {
      pMat = new THREE.MeshStandardMaterial({ map: buildStellarTexture(p.color), roughness: p.rough, metalness: 0.05 });
    }
    
    const mesh = new THREE.Mesh(new THREE.SphereGeometry(radius, 48, 48), pMat);
    mesh.rotation.z = p.tilt * DEG_TO_RAD;
    pGroup.add(mesh);
    
    if (p.hasRings) {
      const rGeo = new THREE.RingGeometry(radius * p.ringIn, radius * p.ringOut, 64), uvAttr = rGeo.attributes.uv, pos = rGeo.attributes.position, v = new THREE.Vector3();
      for (let i = 0; i < pos.count; i++) {
        v.fromBufferAttribute(pos, i);
        uvAttr.setXY(i, (v.length() - (radius * p.ringIn)) / ((radius * p.ringOut) - (radius * p.ringIn)), 0.5);
      }
      const ringMesh = new THREE.Mesh(rGeo, new THREE.MeshBasicMaterial({ map: buildRingTexture(p.color), side: THREE.DoubleSide, transparent: true, opacity: 0.82 }));
      ringMesh.rotation.x = Math.PI / 2; pGroup.add(ringMesh);
    }
    
    const hitMesh = new THREE.Mesh(new THREE.SphereGeometry(Math.max(radius * 1.5, 1.4), 8, 8), new THREE.MeshBasicMaterial({ visible: false }));
    pGroup.add(hitMesh);
    
    const orbitLineGeo = generateOrbitConicGeometry(p);
    const orbitLine = new THREE.Line(orbitLineGeo, new THREE.LineBasicMaterial({ color: 0xffffff, transparent: true, opacity: 0.12 }));
    orbitLinesGroup.add(orbitLine);
    
    const moonEntries = [];
    if (p.moons) {
      p.moons.forEach((m, mIdx) => {
        const mPivot = new THREE.Group(), mRadius = getVisualRadius(m.radiusKm);
        const mMesh = new THREE.Mesh(new THREE.SphereGeometry(mRadius, 16, 16), new THREE.MeshStandardMaterial({ color: m.color, roughness: 0.9 }));
        mMesh.position.set(radius * 2.0 + (mIdx * 1.2) + 1.0, 0, 0); mPivot.add(mMesh); pGroup.add(mPivot);
        moonEntries.push({ data: m, pivot: mPivot, speed: (2 * Math.PI) / m.period, rotAngle: Math.random() });
      });
    }
    
    spaceFrameGroup.add(pGroup);
    const lbl = document.createElement('div'); lbl.className = 'body-label'; lbl.textContent = p.name;
    labelLayer.appendChild(lbl);
    
    registry.push({ data: p, mesh: mesh, hitMesh: hitMesh, group: pGroup, orbitLine: orbitLine, moons: moonEntries, labelEl: lbl, radius: radius, localDays: 0 });
  });

  /* ---------------- INTERACTION & RUNTIME UI CONTROLS ---------------- */
  function getSpeedWarpMultiplier() {
    return speedSliderFactor <= 0 ? 1.0 : Math.pow(10, (speedSliderFactor / 100) * 8.5);
  }

  function updateSpeedLabelString() {
    const mult = getSpeedWarpMultiplier();
    speedDisplay.textContent = mult <= 1.0 ? "1.00x (Real-Time)" : `${Math.floor(mult).toLocaleString()}x Warp`;
  }

  speedSlider.addEventListener('input', (e) => { speedSliderFactor = parseFloat(e.target.value); updateSpeedLabelString(); });
  playBtn.addEventListener('click', () => { runSimulation = !runSimulation; playBtn.textContent = runSimulation ? '❚❚' : '▶'; });

  function initializeTelemetryDashboardOutput() {
    bodyListEl.innerHTML = '';
    registry.forEach(entry => {
      const row = document.createElement('div');
      row.className = `tele-row ${entry.data.isGalaxy || entry.data.isSun ? 'special-row' : ''}`;
      row.dataset.id = entry.data.id;
      const hex = entry.data.color ? entry.data.color.toString(16).padStart(6,'0') : 'f4ca64';
      row.innerHTML = `
        <span class="nm"><span class="dot" style="background:#${hex}"></span>${entry.data.name}</span>
        <span class="tv" id="tel-dist-${entry.data.id}">—</span>
        <span class="tv orb" id="tel-vel-${entry.data.id}">—</span>
        <span class="tv" id="tel-rot-${entry.data.id}">—</span>
        <span class="tv" style="color:#ff9e9e">${entry.data.temp || 'N/A'}</span>
        <span class="tv" id="tel-days-${entry.data.id}">0.0</span>
      `;
      row.addEventListener('click', () => triggerCameraFocus(entry));
      bodyListEl.appendChild(row);
    });
  }

  function triggerCameraFocus(entry) {
    activeTrackingTarget = entry; kinematicTransitionActive = true; trackingLerpProgress = 0;
    document.querySelectorAll('.tele-row').forEach(r => r.classList.remove('active'));
    if (entry) {
      const row = bodyListEl.querySelector(`[data-id="${entry.data.id}"]`);
      if (row) row.classList.add('active');
      displayInspectorPanel(entry);
    } else {
      dismissInspectorPanel();
    }
    camLerpStartPos.copy(camera.position);
    const targetWorldPos = new THREE.Vector3();
    if (entry) entry.group.getWorldPosition(targetWorldPos);
    targetLerpEndPos.copy(targetWorldPos);
    
    let targetRadiusDistance = 1500;
    if (entry) {
      if (entry.data.isGalaxy) targetRadiusDistance = 90000;
      else if (entry.data.isSun) targetRadiusDistance = entry.radius * 6.0;
      else targetRadiusDistance = entry.radius * 8.0;
    }
    let angleOffset = new THREE.Vector3().subVectors(camera.position, controls.target).normalize();
    if (angleOffset.lengthSq() === 0) angleOffset.set(0, 0.6, 1).normalize();
    camLerpEndPos.copy(targetLerpEndPos).add(angleOffset.multiplyScalar(targetRadiusDistance));
  }

  function displayInspectorPanel(entry) {
    const p = entry.data;
    document.getElementById('infoName').textContent = p.name;
    document.getElementById('infoType').textContent = p.type || 'Planetary Body';
    const grid = document.getElementById('infoStats'); grid.innerHTML = '';
    
    let stats = p.isGalaxy ? [['Core Distance', '26,700 ly'], ['Structural Class', 'SBbc Spiral'], ['Total Star Mass', '~1.5 Trillion M☉']] :
                 p.isSun ? [['Spectral Class', 'G2V Dwarf'], ['Equatorial Speed', '7,284 km/h'], ['Core Temp', '~15,700,000°C']] : [
                   ['Semi-Major Axis', `${p.a.toFixed(3)} AU`], ['Eccentricity', p.e.toFixed(5)],
                   ['Inclination', `${p.inc}°`], ['Sidereal Period', `${p.period} Days`], ['True Radius', `${p.radiusKm.toLocaleString()} km`]
                 ];
    stats.forEach(([k, v]) => {
      const card = document.createElement('div'); card.className = 'stat';
      card.innerHTML = `<div class="k">${k}</div><div class="v">${v}</div>`; grid.appendChild(card);
    });
    infoPanel.classList.add('show');
  }
  function dismissInspectorPanel() { infoPanel.classList.remove('show'); }
  document.getElementById('closeInfo').addEventListener('click', () => triggerCameraFocus(null));

  function registerToggleSwitch(id, callback) {
    const btn = document.getElementById(id);
    btn.addEventListener('click', () => callback(btn.classList.toggle('on')));
  }
  registerToggleSwitch('tglOrbits', (s) => { orbitLinesGroup.visible = s; });
  registerToggleSwitch('tglLabels', (s) => { drawHUDLabels = s; });
  registerToggleSwitch('tglMoons', (s) => registry.forEach(b => b.moons.forEach(m => m.pivot.visible = s)));
  registerToggleSwitch('tglTrue', (s) => {
    useTrueDistances = s; orbitLinesGroup.clear();
    registry.forEach(entry => {
      if (entry.data.isSun || entry.data.isGalaxy) return;
      entry.orbitLine = new THREE.Line(generateOrbitConicGeometry(entry.data), new THREE.LineBasicMaterial({ color: 0xffffff, transparent: true, opacity: 0.12 }));
      orbitLinesGroup.add(entry.orbitLine);
    });
  });

  document.getElementById('resetBtn').addEventListener('click', () => {
    totalEpochDays = (Date.now() - Date.UTC(2000, 0, 1, 12, 0, 0)) / 86400000;
    speedSlider.value = 0; speedSliderFactor = 0; updateSpeedLabelString();
    runSimulation = true; playBtn.textContent = '❚❚'; registry.forEach(r => r.localDays = 0);
    triggerCameraFocus(registry[0]);
  });

  /* ---------------- ENGINE ANIMATION TICK LOOP ---------------- */
  function executeEngineLoop(currentTimeStamp) {
    requestAnimationFrame(executeEngineLoop);
    const deltaMs = Math.min(currentTimeStamp - lastFrameTimeStamp, 100);
    lastFrameTimeStamp = currentTimeStamp;
    
    let frameStepDays = 0;
    if (runSimulation) {
      frameStepDays = (deltaMs / 86400000) * getSpeedWarpMultiplier();
      totalEpochDays += frameStepDays;
    }
    
    sunShaderMat.uniforms.uTime.value = currentTimeStamp * 0.0004;
    const sunWPos = new THREE.Vector3(); sunMesh.getWorldPosition(sunWPos);
    gasGiantUniforms.forEach(u => { u.uTime.value = currentTimeStamp * 0.0001; u.uSunPos.value.copy(sunWPos); });
    galaxyMesh.rotation.y += runSimulation ? frameStepDays * 0.00002 : 0;
    
    registry.forEach(entry => {
      if (entry.data.isGalaxy) return;
      if (entry.data.isSun) {
        if (runSimulation) entry.localDays += Math.abs(frameStepDays / SUN_CONFIG.rotDays);
        entry.mesh.rotation.y += runSimulation ? (frameStepDays / SUN_CONFIG.rotDays) * Math.PI * 2 : 0;
        document.getElementById(`tel-dist-${entry.data.id}`).textContent = "26.7k ly";
        document.getElementById(`tel-vel-${entry.data.id}`).textContent = "230 km/s";
        document.getElementById(`tel-rot-${entry.data.id}`).textContent = "7,284 km/h";
        document.getElementById(`tel-days-${entry.data.id}`).textContent = entry.localDays.toFixed(1);
        return;
      }
      
      const p = entry.data;
      const { rAU, trueAnomaly } = calculateOrbitalState(p, totalEpochDays);
      const visRadiusVec = getRadiusVectorDistance(rAU), w = p.peri * DEG_TO_RAD, inc = p.inc * DEG_TO_RAD, node = p.node * DEG_TO_RAD, planeAngle = trueAnomaly + w;
      const xPlane = visRadiusVec * Math.cos(planeAngle), zPlane = visRadiusVec * Math.sin(planeAngle);
      
      entry.group.position.set(
        xPlane * Math.cos(node) - zPlane * Math.sin(node) * Math.cos(inc),
        zPlane * Math.sin(inc),
        xPlane * Math.sin(node) + zPlane * Math.cos(node) * Math.cos(inc)
      );
      
      if (runSimulation) {
        entry.localDays += Math.abs(frameStepDays / p.rot);
        entry.mesh.rotation.y += (frameStepDays / p.rot) * Math.PI * 2;
        entry.moons.forEach(m => { m.rotAngle += m.speed * frameStepDays; m.pivot.rotation.y = m.rotAngle; });
      }
      
      document.getElementById(`tel-dist-${p.id}`).textContent = `${rAU.toFixed(2)} AU`;
      document.getElementById(`tel-vel-${p.id}`).textContent = `${getInstantaneousVelocity(rAU, p.a).toFixed(1)} km/s`;
      document.getElementById(`tel-rot-${p.id}`).textContent = `${Math.round((2.0 * Math.PI * p.radiusKm) / (Math.abs(p.rot) * 24.0)).toLocaleString()} km/h`;
      document.getElementById(`tel-days-${p.id}`).textContent = entry.localDays.toFixed(1);
    });
    
    const dateObject = new Date(Date.UTC(2000, 0, 1, 12, 0, 0) + (totalEpochDays * 86400000));
    dateDisplay.textContent = dateObject.toLocaleDateString(undefined, { year: 'numeric', month: 'short', day: 'numeric' }) + " " + dateObject.toLocaleTimeString(undefined, { hour: '2-digit', minute: '2-digit', hour12: false });
    
    if (kinematicTransitionActive) {
      trackingLerpProgress += 0.025;
      if (trackingLerpProgress >= 1.0) { trackingLerpProgress = 1.0; kinematicTransitionActive = false; }
      const ease = trackingLerpProgress < 0.5 ? 4.0 * Math.pow(trackingLerpProgress, 3) : 1.0 - Math.pow(-2.0 * trackingLerpProgress + 2.0, 3) / 2.0;
      const targetCurrentWorldPos = new THREE.Vector3(); if (activeTrackingTarget) activeTrackingTarget.group.getWorldPosition(targetCurrentWorldPos);
      controls.target.addVectors(controls.target, targetCurrentWorldPos).multiplyScalar(ease); // Structural interpolation update
      camera.position.lerpVectors(camLerpStartPos, camLerpEndPos, ease);
    } else if (activeTrackingTarget) {
      const targetCurrentWorldPos = new THREE.Vector3(); activeTrackingTarget.group.getWorldPosition(targetCurrentWorldPos);
      const trackingDeltaOffset = new THREE.Vector3().subVectors(targetCurrentWorldPos, controls.target);
      controls.target.copy(targetCurrentWorldPos); camera.position.add(trackingDeltaOffset);
    }
    
    controls.update();
    
    registry.forEach(entry => {
      const worldPos = new THREE.Vector3(); entry.group.getWorldPosition(worldPos);
      const proj = worldPos.clone().project(camera);
      if (drawHUDLabels && proj.z <= 1.0) {
        entry.labelEl.style.display = 'block';
        entry.labelEl.style.left = `${(proj.x * 0.5 + 0.5) * window.innerWidth}px`;
        entry.labelEl.style.top = `${(-proj.y * 0.5 + 0.5) * window.innerHeight}px`;
      } else { entry.labelEl.style.display = 'none'; }
    });
    
    renderer.render(scene, camera);
  }

  // Engine Event Listeners & Bootstrapping
  window.addEventListener('resize', () => {
    camera.aspect = window.innerWidth / window.innerHeight; camera.updateProjectionMatrix();
    renderer.setSize(window.innerWidth, window.innerHeight);
  });

  toggleDashBtn.addEventListener('click', () => {
    toggleDashBtn.textContent = document.getElementById('dashboard').classList.toggle('collapsed') ? '▸' : '▾';
  });

  window.addEventListener('load', () => {
    initializeTelemetryDashboardOutput();
    triggerCameraFocus(registry[0]);
    setTimeout(() => {
      const loader = document.getElementById('loading');
      loader.style.opacity = '0'; setTimeout(() => loader.style.display = 'none', 400);
    }, 500);
  });

  // Start Frame Loop
  requestAnimationFrame(executeEngineLoop);

})();