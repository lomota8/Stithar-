const http=require('http'),fs=require('fs'),crypto=require('crypto'),{WebSocketServer}=require('ws');
const TOKEN=process.env.BOT_TOKEN,R=1400,DT=1/30,PASS=process.env.ADMIN_PASSWORD;
const cfg={fee:.1,bots:14,bonus:300};
const FILE=__dirname+'/data.json';
const rad=c=>Math.min(21,4.2+Math.sqrt(c)*.38),BETS=[50,100,200,500,1000];
const blank=()=>({rating:0,won:0,kills:0,games:0});
const fix=x=>Math.round(x*10)/10,users=new Map();let snakes=[],orbs=[],rake=0,ids=0;
const page=()=>fs.readFileSync(__dirname+'/index.html');
try{const d=JSON.parse(fs.readFileSync(FILE));Object.assign(cfg,d.cfg);rake=d.rake;for(const[k,v]of d.users)users.set(k,{...v,stats:v.stats||blank(),snake:null,send(){}})}catch(e){}
const save=()=>fs.writeFile(FILE,JSON.stringify({cfg,rake,users:[...users].map(([k,u])=>[k,{bank:u.bank,bonus:u.bonus,banned:u.banned,name:u.name,stats:u.stats,next:u.next}])}),()=>{});
setInterval(save,10000);
let fails=0;setInterval(()=>fails=0,60000);
const allowed=p=>{if(!PASS||fails>20)return false;const h=x=>crypto.createHash('sha256').update(String(x)).digest();const ok=crypto.timingSafeEqual(h(p),h(PASS));if(!ok)fails++;return ok};
function kick(u,text){if(u.snake)die(u.snake,text);u.send({end:text});if(u.ws)u.ws.close()}
function admin(m){
 const u=users.get(m.id),n=Number(m.n);
 if(m.do==='ban'&&u){u.banned=true;kick(u,'Ваш аккаунт заблокирован')}
 if(m.do==='unban'&&u)u.banned=false;
 if(m.do==='kick'&&u)kick(u,'Вас отключил администратор');
 if(m.do==='give'&&u&&Number.isFinite(n))u.bank=Math.max(0,fix(u.bank+n));
 if(m.do==='say')for(const x of users.values())x.send({note:String(m.text).slice(0,200)});
 if(m.do==='cfg'&&Number.isFinite(n)){if(m.key==='fee')cfg.fee=Math.min(.3,Math.max(0,n/100));if(m.key==='bots')cfg.bots=Math.min(20,Math.max(0,n|0));if(m.key==='bonus')cfg.bonus=Math.min(10000,Math.max(0,n|0))}
 if(m.do!=='list'){console.log('admin',new Date().toISOString(),m.do,m.id||'',m.n??m.text??'');save()}
 return{rake,cfg,online:[...users.values()].filter(x=>x.ws&&x.ws.readyState===1).length,users:[...users].map(([id,x])=>({id,name:x.name,bank:x.bank,banned:!!x.banned,online:!!(x.ws&&x.ws.readyState===1),playing:!!x.snake}))}
}
const server=http.createServer((q,s)=>{
 if(q.url==='/api'&&q.method==='POST'){let b='';q.on('data',d=>{b+=d;if(b.length>4096)q.destroy()});q.on('end',()=>{let m;try{m=JSON.parse(b)}catch(e){m={}}
  if(!m||!allowed(m.pass)){s.writeHead(403);return s.end()}
  s.writeHead(200,{'content-type':'application/json'});s.end(JSON.stringify(admin(m)))});return}
 if(q.url==='/admin'){s.writeHead(200,{'content-type':'text/html; charset=utf-8'});return s.end(fs.readFileSync(__dirname+'/admin.html'))}s.writeHead(200,{'content-type':'text/html; charset=utf-8','cache-control':'no-cache'});s.end(page())});

// Проверка, что игрок действительно пришёл из Telegram
function who(init){
 if(!TOKEN)return'guest'+(++ids);
 const p=new URLSearchParams(String(init)),hash=p.get('hash');p.delete('hash');
 const data=[...p].map(([k,v])=>k+'='+v).sort().join('\n');
 const key=crypto.createHmac('sha256','WebAppData').update(TOKEN).digest();
 if(crypto.createHmac('sha256',key).update(data).digest('hex')!==hash)return null;
 if(Date.now()/1000-p.get('auth_date')>86400)return null;
 try{return'tg'+JSON.parse(p.get('user')).id}catch(e){return null}
}
const bet=100,me=null;let events=[];
const spawnBurst=(x,y,color)=>events.push([Math.round(x),Math.round(y),color]);
function mk(x,y,color,chips){return{x,y,a:Math.random()*6.28,color,chips:chips||100,trail:[],t:0,dash:0,cool:0,wait:0,goal:0,burn:0,glow:0,coil:0}}
function danger(s,a,look=4){
  for(let i=1;i<=look;i++){
    const d=26*i;
    const x=s.x+Math.cos(a)*d,y=s.y+Math.sin(a)*d;
    if(Math.hypot(x,y)>R-32)return true;
    const selfR=rad(s.chips)*.55;
    for(let j=8;j<s.trail.length;j+=3){
      if(Math.hypot(s.trail[j][0]-x,s.trail[j][1]-y)<selfR+8)return true;
    }
    for(const o of snakes){
      if(o===s)continue;
      const r=rad(o.chips)*.75;
      for(let j=0;j<o.trail.length;j+=2){
        if(Math.hypot(o.trail[j][0]-x,o.trail[j][1]-y)<r+11)return true;
      }
    }
  }
  return false;
}
function think(s,dt){
  s.t-=dt;s.dash=(s.dash||0)-dt;s.cool=(s.cool||0)-dt;

  // small = aggressive, large = cautious
  const isSmall=s.chips<bet*1.3;
  const isLarge=s.chips>bet*2.2;

  // --- food ---
  let bestOrb=null,bestOrbScore=-1e9;
  for(const o of orbs){
    if(o.boost&&o.v<.12)continue;
    const dx=o.x-s.x,dy=o.y-s.y,d=Math.hypot(dx,dy);
    if(d>380)continue;
    const ang=Math.atan2(dy,dx);
    const align=Math.cos(ang-s.a);
    const score=o.v*28 - d*.25 + (align>0.45?55:0) + (o.death?40:0);
    if(score>bestOrbScore){bestOrbScore=score;bestOrb=o}
  }

  // --- other snakes ---
  let prey=null,preyScore=-1e9,threat=null,threatDist=isLarge?260:180;
  let crowdX=0,crowdY=0,crowdN=0;
  for(const o of snakes){
    if(o===s)continue;
    const dx=o.x-s.x,dy=o.y-s.y,d=Math.hypot(dx,dy);

    if(d<200&&Math.abs(o.chips-s.chips)<s.chips*0.5){
      crowdX-=dx/(d||1);crowdY-=dy/(d||1);crowdN++;
    }

    if(isSmall){
      // hunt everyone; prefer slightly larger
      if(d<380){
        const sizeBias=o.chips>=s.chips?1.4:1.0;
        const score=sizeBias*200 - d + (o.chips>s.chips*1.6?-50:0);
        if(score>preyScore){preyScore=score;prey=o}
      }
      if(d<threatDist&&o.chips>s.chips*2.5){threatDist=d;threat=o}
    }else if(isLarge){
      // only easy kills
      if(d<300&&o.chips<s.chips*0.55){
        const score=300-d;
        if(score>preyScore){preyScore=score;prey=o}
      }
      if(d<threatDist&&o.chips>s.chips*0.85){threatDist=d;threat=o}
      if(d<160){crowdX-=dx/(d||1);crowdY-=dy/(d||1);crowdN++}
    }else{
      if(d<340&&o.chips<s.chips*0.85){
        const score=250-d;
        if(score>preyScore){preyScore=score;prey=o}
      }
      if(d<threatDist&&o.chips>s.chips*1.2){threatDist=d;threat=o}
    }
  }

  let want=s.a;

  // LARGE: safety first
  if(isLarge&&threat&&threatDist<200){
    want=Math.atan2(s.y-threat.y,s.x-threat.x);
    if(s.cool<=0&&threatDist<140){s.dash=.5;s.cool=2.2}
  }
  else if(isLarge&&crowdN>=2){
    want=Math.atan2(crowdY,crowdX)+(Math.random()-.5)*.5;
  }
  // SMALL: only flee from huge
  else if(isSmall&&threat&&threatDist<110){
    want=Math.atan2(s.y-threat.y,s.x-threat.x);
    if(s.cool<=0){s.dash=.45;s.cool=2.5}
  }
  else if(isLarge&&bestOrb&&bestOrbScore>15){
    want=Math.atan2(bestOrb.y-s.y,bestOrb.x-s.x);
  }
  // SMALL: aggressive hunt
  else if(isSmall&&prey){
    const lead=Math.min(150,Math.hypot(prey.x-s.x,prey.y-s.y)*.55);
    want=Math.atan2(prey.y+Math.sin(prey.a)*lead-s.y,prey.x+Math.cos(prey.a)*lead-s.x);
    if(s.cool<=0&&Math.random()<dt*1.6){s.dash=.4+Math.random()*.55;s.cool=2.2+Math.random()*2}
  }
  else if(bestOrb&&bestOrbScore>18){
    want=Math.atan2(bestOrb.y-s.y,bestOrb.x-s.x);
  }
  else if(prey){
    const lead=Math.min(130,Math.hypot(prey.x-s.x,prey.y-s.y)*.55);
    want=Math.atan2(prey.y+Math.sin(prey.a)*lead-s.y,prey.x+Math.cos(prey.a)*lead-s.x);
    if(!isLarge&&s.cool<=0&&Math.random()<dt*1.2){
      s.dash=.4+Math.random()*.45;s.cool=2.6+Math.random()*2;
    }
  }
  else if(crowdN>=1&&Math.hypot(crowdX,crowdY)>0.15){
    want=Math.atan2(crowdY,crowdX)+(Math.random()-.5)*.5;
  }
  else if(s.t<=0){
    s.t=1.0+Math.random()*1.8;
    const distFromCenter=Math.hypot(s.x,s.y);
    if(distFromCenter>R*0.72) want=Math.atan2(-s.y,-s.x)+(Math.random()-.5)*.8;
    else want=(s.wander||Math.random()*6.28)+(Math.random()-.5)*1.2;
    s.wander=want;
  }else{
    want=s.goal||s.a;
  }

  const offsets=[0,.35,-.35,.7,-.7,1.15,-1.15,1.8,-1.8,2.4,-2.4,3.0];
  for(const k of offsets){
    const cand=want+k;
    if(!danger(s,cand,isLarge?5:4)){
      if(Math.abs(k)>.8)s.dash=0;
      return cand;
    }
  }
  return want+Math.PI;
}

function drop(s,sum){
  // evenly spaced; each orb gives 2/4/6/8/10 mass — 5 sizes, not huge
  const trail=s.trail.length?s.trail:[[s.x,s.y]];
  const sizes=[2,4,6,8,10];
  let left=fix(sum);
  const drops=[];
  while(left>=2){
    let options=sizes.filter(v=>v<=left);
    if(!options.length)break;
    const v=options[Math.floor(Math.random()*options.length)];
    drops.push(v);
    left=fix(left-v);
  }
  if(left>0&&drops.length) drops[drops.length-1]=fix(drops[drops.length-1]+left);

  const n=Math.max(1,drops.length);
  for(let i=0;i<n;i++){
    const idx=Math.min(trail.length-1,Math.floor(i*(trail.length-1)/(n-1||1)));
    const p=trail[idx];
    const q=Math.min(1,(R-20)/Math.max(1,Math.hypot(p[0],p[1])));
    const jx=(Math.random()-0.5)*32;
    const jy=(Math.random()-0.5)*32;
    const v=drops[i];
    // size tier 0..4 for drawing
    const sizeIdx=Math.max(0,sizes.indexOf(v)>=0?sizes.indexOf(v):2);
    orbs.push({
      x:p[0]*q+jx,
      y:p[1]*q+jy,
      v,
      death:true,
      sizeIdx,
      color:'hsl('+Math.random()*360+' 90% 62%)',
      pulse:Math.random()*6.28
    });
  }
  spawnBurst(s.x,s.y,s.color,14,90);
}

function spawnFood(n){
  for(let i=0;i<n;i++){
    const a=Math.random()*6.28,d=Math.random()*(R-40);
    // smaller ambient food
    const sz=0.05+Math.random()*0.12;
    orbs.push({
      x:Math.cos(a)*d+(Math.random()*30-15),
      y:Math.sin(a)*d+(Math.random()*30-15),
      v:fix(sz*10)/10,
      small:true,
      ambient:true,
      color:'hsl('+Math.random()*360+' 88% 64%)',
      pulse:Math.random()*6.28
    });
  }
}

function spot(){const a=Math.random()*6.28,d=380+Math.random()*(R-480);return[Math.cos(a)*d,Math.sin(a)*d]}
function make(color,user){const[x,y]=spot();return Object.assign(mk(x,y,color,100),{id:++ids,user,aim:0,boost:false,hold:0})}
const COLS=['#ff6b6b','#6bc5ff','#c99bff','#ff9f43','#7dff6b','#ff6bd6','#35e0e0','#ff8c1a','#3b82ff'];
function die(s,text,killer){
 snakes=snakes.filter(o=>o!==s);
 const fee=fix(s.chips*cfg.fee);rake=fix(rake+fee);drop(s,s.chips-fee);
 if(killer&&killer.user){killer.user.stats.kills++;killer.user.stats.rating+=8}
 if(s.user){s.user.stats.rating=Math.max(0,s.user.stats.rating-12);s.user.snake=null;s.user.send({end:text||'Вы проиграли '+s.chips+' фишек'})}
}
if(!orbs.length)spawnFood(200);
function tick(){
 const dt=DT;
 while(snakes.filter(s=>!s.user).length<cfg.bots){const b=make(COLS[Math.random()*COLS.length|0],null);b.chips=40+Math.random()*95|0;snakes.push(b)}
 for(const s of snakes){
  if(!s.user){s.wait=(s.wait||0)-dt;if(s.wait<=0){s.wait=.1;s.goal=think(s,.1)}}
    const want=s.user?s.aim:s.goal;
    const d=Math.atan2(Math.sin(want-s.a),Math.cos(want-s.a));
    // base turn rate (slightly higher for better circling)
    let turn=Math.max(2.35,5.7-Math.max(0,Math.sqrt(s.chips)-10)*.07)*dt;
    // circle-tighten assist (Slither-style): sustained hard turn → tighter curve
    const absD=Math.abs(d);
    if(absD>0.35){
      s.coil=(s.coil||0)+dt*(absD>0.9?1.4:1);
      // after holding a curve, allow sharper turn so the loop naturally shrinks
      if(s.coil>0.25) turn*=1+Math.min(0.55,s.coil*0.35);
    }else{
      s.coil=Math.max(0,(s.coil||0)-dt*2.5);
    }
    // boosting while turning closes the circle faster
    if((s.user?s.boost:s.dash>0)&&absD>0.4) turn*=1.18;
    s.a+=Math.max(-turn,Math.min(turn,d));

    const fast=s.chips>20&&(s.user?s.boost:s.dash>0);
    // gradual glow: rises from head, fades when boost stops
    if(fast) s.glow=Math.min(1,(s.glow||0)+dt*2.8);
    else s.glow=Math.max(0,(s.glow||0)-dt*3.5);

    if(fast){
      s.burn=(s.burn||0)+dt;
      while(s.burn>=.18){
        s.burn-=.18;
        s.chips=fix(s.chips-.2);
        const p=s.trail[s.trail.length-1]||[s.x,s.y];
        const spread=8+Math.random()*8;
        const ang=s.a+Math.PI+(Math.random()-.5)*.85;
        orbs.push({
          x:p[0]+Math.cos(ang)*spread*(.25+Math.random()*.55),
          y:p[1]+Math.sin(ang)*spread*(.25+Math.random()*.55),
          v:.2,
          small:true,
          boost:true,
          color:'hsl('+Math.random()*360+' 88% 64%)',
          pulse:Math.random()*6.28
        });
        
      }
    }

    const v=fast?225:s.user?132:118;
    s.x+=Math.cos(s.a)*v*dt;
    s.y+=Math.sin(s.a)*v*dt;

    if(!s.trail.length)s.trail.push([s.x,s.y]);
    let[px,py]=s.trail[0],gap=Math.hypot(s.x-px,s.y-py);
    // soft overlap spacing like classic Slither
    const stepLen=Math.max(3.8, rad(s.chips)*0.68);
    while(gap>=stepLen){
      px+=(s.x-px)*stepLen/gap;py+=(s.y-py)*stepLen/gap;
      s.trail.unshift([px,py]);gap-=stepLen;
    }
    // starts short, grows stronger in length with mass
    const maxLen=5+Math.sqrt(s.chips)*2.15|0;
    if(s.trail.length>maxLen)s.trail.length=maxLen;
  
 }
 for(const s of[...snakes]){
  if(!snakes.includes(s))continue;
  const k=snakes.find(o=>o!==s&&o.trail.some(p=>Math.hypot(p[0]-s.x,p[1]-s.y)<rad(o.chips)+rad(s.chips)*.55));
  if(k||Math.hypot(s.x,s.y)>R)die(s,null,k);
 }
 for(const s of snakes)orbs=orbs.filter(o=>{if(Math.hypot(o.x-s.x,o.y-s.y)>rad(s.chips)+10)return true;s.chips=fix(s.chips+o.v);return false});
 if(orbs.length<120)spawnFood(25);
 if(orbs.length>900)orbs.splice(0,orbs.length-900);
 for(const s of[...snakes]){
  if(!s.user)continue;
  s.hold=Math.hypot(s.x,s.y)<72&&s.trail.length>5?s.hold+dt:0;
  if(s.hold<5)continue;
  const u=s.user,profit=fix(s.chips-s.bet);u.bank=fix(u.bank+s.chips);
  if(profit>0){u.stats.won=fix(u.stats.won+profit);u.stats.rating+=20+Math.min(30,Math.round(profit/s.bet*20))}
  snakes=snakes.filter(o=>o!==s);u.snake=null;u.send({end:'Вы вышли и забрали '+s.chips+' фишек',bank:u.bank});
 }
 for(const u of users.values()){
  if(!u.ws||u.ws.readyState!==1)continue;
  if(u.snake)u.view=[u.snake.x,u.snake.y];
  const[cx,cy]=u.view||[0,0],near=(x,y,m)=>Math.abs(x-cx)<500+m&&Math.abs(y-cy)<700+m;
  const sn=snakes.filter(o=>o===u.snake||near(o.x,o.y,0)||o.trail.some(p=>near(p[0],p[1],0))).map(o=>[o.id,Math.round(o.x),Math.round(o.y),+o.a.toFixed(2),o.chips,o.color,o.trail.map(p=>[Math.round(p[0]),Math.round(p[1])]),+(o.glow||0).toFixed(2)]);
  const ob=orbs.filter(o=>near(o.x,o.y,0)).map(o=>[Math.round(o.x),Math.round(o.y),o.v,o.death?1:o.boost?2:o.ambient?3:0,o.sizeIdx??2,parseInt(o.color.slice(4))]);
  u.send({s:sn,o:ob,e:events.filter(e=>near(e[0],e[1],0)),bank:u.bank,stats:u.stats,next:u.next||0,me:u.snake&&u.snake.id,hold:u.snake?u.snake.hold:0});
 }
 events=[];
}
new WebSocketServer({server,maxPayload:4096}).on('connection',ws=>{
 let u=null,id=null;
 ws.on('error',()=>{});
 ws.on('message',raw=>{
  let m;try{m=JSON.parse(raw)}catch(e){return}
  if(!m)return;
  if(m.t==='hi'&&!u){
   id=who(m.init);if(!id){ws.send(JSON.stringify({end:'Откройте игру через Telegram'}));return ws.close()}
   u=users.get(id)||{bank:1000,bonus:0,snake:null,stats:blank(),next:0};
   if(u.banned){ws.send(JSON.stringify({end:'Ваш аккаунт заблокирован'}));u=null;return ws.close()}
   if(u.ws&&u.ws!==ws)u.ws.close();
   try{const t=JSON.parse(new URLSearchParams(String(m.init)).get('user'));u.name=(t.username?'@'+t.username:t.first_name)||id}catch(e){u.name=id}
   u.ws=ws;u.send=x=>{if(u.ws.readyState===1&&u.ws.bufferedAmount<1e6)u.ws.send(JSON.stringify(x))};users.set(id,u);
  }
  if(!u||u.ws!==ws)return;
  if(u.banned)return;
  if(m.t==='ad'&&Date.now()>=(u.next||0)){u.bank=fix(u.bank+cfg.bonus);u.next=Date.now()+3*36e5}
  if(m.t==='play'&&!u.snake){
   const stake=BETS.includes(m.bet)?m.bet:100;
   if(u.bank<stake)return u.send({end:'Не хватает фишек'});
   u.bank=fix(u.bank-stake);u.stats.games++;u.snake=make(/^#[0-9a-f]{6}$/i.test(m.color)?m.color:'#ffffff',u);u.snake.chips=u.snake.bet=stake;snakes.push(u.snake);
  }
  if(m.t==='in'&&u.snake){if(Number.isFinite(m.a))u.snake.aim=m.a;u.snake.boost=m.b===true}
 });
 ws.on('close',()=>{if(u&&u.ws===ws&&u.snake)die(u.snake)});
});
setInterval(tick,DT*1000);
server.listen(process.env.PORT||3000);
