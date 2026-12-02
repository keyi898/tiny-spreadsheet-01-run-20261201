import{mkdirSync as M,readdirSync as R,readFileSync as F,writeFileSync as W}from'node:fs';
import{join as J}from'node:path';
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
const E=c=>({e:c}),X=v=>v!==null&&typeof v=='object',TY=v=>typeof v,NR=/^[+-]?(\d+\.?\d*|\.\d+)(e[+-]?\d+)?%?$/i;
const isN=v=>TY(v)=='number',isS=v=>TY(v)=='string',isB=v=>TY(v)=='boolean';
const DV='#DIV/0!',VL='#VALUE!',RF='#REF!',NM='#NAME?',NA='#N/A',NU='#NUM!',D0=Date.UTC(1899,11,30);
const TH=c=>{throw E(c)},FN=n=>{if(!isFinite(n))TH(NU);return n},TI=v=>Math.trunc(TN(v)),GX=v=>{if(X(v))throw v;return v};
const TN=v=>{if(isN(v))return v;if(isB(v))return v?1:0;if(v===null)return 0;const s=v.trim();if(!NR.test(s))TH(VL);const p=s.endsWith('%'),n=+(p?s.slice(0,-1):s);return p?n/100:n};
const TT=v=>isS(v)?v:v===null?'':isB(v)?v?'TRUE':'FALSE':String(+v.toPrecision(15));
const TB=v=>isB(v)?v:isN(v)?v!==0:v===null?false:v.toUpperCase()=='TRUE'?true:v.toUpperCase()=='FALSE'?false:TH(VL);
function CP(a,b){if(a===null)a=b===null?0:isN(b)?0:isS(b)?'':false;if(b===null)b=isN(a)?0:isS(a)?'':false;if(isN(a)&&isN(b))return a<b?-1:a>b?1:0;if(isS(a)&&isS(b)){const u=a.toLowerCase(),w=b.toLowerCase();return u<w?-1:u>w?1:0}if(isB(a)&&isB(b))return a===b?0:a?1:-1;return isN(a)?-1:isN(b)?1:isS(a)?-1:1}
function LK(val,cs,t){let b=-1;for(let i=0;i<cs.length;i++){const c=cs[i];if(c===null||X(c)||TY(c)!==TY(val))continue;const d=CP(c,val);if(!t){if(!d)return i}else if(d*t>0)break;else b=i}return b}
function PS(s){
let p=0;const at=c=>{while(s[p]==' ')p++;return s.startsWith(c,p)},eat=c=>{if(at(c)){p+=c.length;return 1}return 0},sl=()=>s.slice(p);
const LV=[['<>','<=','>=','=','<','>'],['&'],['+','-'],['*','/'],['^']];
function ex(l=0){if(l>4){if(eat('-'))return['u','-',ex(5)];if(eat('+'))return['u','+',ex(5)];let a=pr();while(eat('%'))a=['%',a];return a}let a=ex(l+1);for(;;){const op=LV[l].find(o=>at(o));if(!op)return a;p+=op.length;a=['b',op,a,ex(l+1)]}}
function wd(){at('');const m=/^[\w$]+/.exec(sl());p+=m[0].length;return m[0]}
function rf(w){const m=/^\$?([A-Za-z])\$?(\d+)$/.exec(w);if(!m)return null;const c=m[1].charCodeAt(0)%32,r=+m[2];return r>=1&&r<=999?[c,r]:null}
function pr(){at('');if(eat('(')){const e=ex();eat(')');return e}let m=/^"((?:""|[^"])*)"/.exec(sl());if(m){p+=m[0].length;return['s',m[1].replaceAll('""','"')]}m=/^\d+(\.\d+)?/.exec(sl());if(m){p+=m[0].length;return['n',+m[0]]}const w=wd();if(eat('(')){const a=[];if(!at(')')){a.push(ex());while(eat(','))a.push(ex())}eat(')');return['c',w.toUpperCase(),a]}const f=rf(w);if(f){if(eat(':')){const g=rf(wd());if(g)return['g',Math.min(f[0],g[0]),Math.min(f[1],g[1]),Math.max(f[0],g[0]),Math.max(f[1],g[1])];return['?']}return['r',f[0],f[1]]}const u=w.toUpperCase();return u=='TRUE'?['t',true]:u=='FALSE'?['t',false]:['?']}
return ex()}
function SV(text){
const forms=new Map(),lits=new Map(),order=[],memo=new Map(),stk=[];
text.split('\n').forEach(line=>{if(!line)return;const[ref,ct]=line.split('\t'),k=+ref.slice(1)*32+ref.charCodeAt(0)-64;if(ct[0]=='='){forms.set(k,PS(ct.slice(1)));order.push([k,ref])}else lits.set(k,ct[0]=="'"?ct.slice(1):ct=='TRUE'?true:ct=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(ct)?+ct:ct)});
function CV(k){let v=memo.get(k);if(v!==undefined)return v;const ast=forms.get(k);if(ast===undefined)return lits.get(k)??null;const ci=stk.indexOf(k);if(ci>=0){for(let j=ci;j<stk.length;j++)memo.set(stk[j],E('#CIRC!'));stk.length=ci;return memo.get(k)}stk.push(k);try{v=EV(ast)}catch(e){v=X(e)?e:E(VL)}if(stk.at(-1)===k)stk.pop();return memo.has(k)?memo.get(k):(memo.set(k,v),v)}
function EV(q){const k=q[0];if('nst'.includes(k))return q[1];if(k=='?')TH(NM);if(k=='r')return GX(CV(q[2]*32+q[1]));if(k=='g')TH(VL);if(k=='%')return FN(TN(EV(q[1]))/100);if(k=='u')return q[1]=='+'?EV(q[2]):FN(-TN(EV(q[2])));if(k=='c')return CL(q[1],q[2]);const[,op,l,r]=q;if(op=='&'){const a=TT(EV(l));const b=TT(EV(r));return a+b}if(!'+-*/^'.includes(op)){const d=CP(EV(l),EV(r));return op=='='?d===0:op=='<>'?d!==0:op=='<'?d<0:op=='>'?d>0:op=='<='?d<=0:d>=0}const a=TN(EV(l)),b=TN(EV(r));if(op=='+')return FN(a+b);if(op=='-')return FN(a-b);if(op=='*')return FN(a*b);if(op=='/'){if(b===0)TH(DV);return FN(a/b)}if(a===0&&b===0)TH(NU);if(a===0&&b<0)TH(DV);const v=a**b;if(v!==v)TH(NU);return FN(v)}
const RD=q=>q[0]=='r'?[1,1]:q[0]=='g'?[q[3]-q[1]+1,q[4]-q[2]+1]:null;
const RA=(q,r,c)=>q[0]=='r'?CV(q[2]*32+q[1]):CV((q[2]+r-1)*32+q[1]+c-1);
function RC(q){const d=RD(q);if(!d)return null;const o=[];for(let r=1;r<=d[1];r++)for(let c=1;c<=d[0];c++)o.push(RA(q,r,c));return o}
function CL(name,args){
const n=args.length,[A,B,C,D]=args,CK=(a,b)=>{if(n<a||n>b)TH(VL)},EA=(fr,fv)=>args.forEach(a=>{const rc=RC(a);rc?fr(rc):fv(a)});
let nums,s,mn,mx,cnt,val,dims,col,idx,row,type,out,t,y,mo,d,dt,approx,x;
switch(name){
case 'SUM':case 'AVERAGE':case 'MIN':case 'MAX':
CK(1,99);nums=[];EA(rc=>{for(const v of rc){GX(v);if(isN(v))nums.push(v)}},a=>nums.push(TN(EV(a))));s=0;mn=1/0;mx=-1/0;nums.forEach(z=>{s+=z;if(z<mn)mn=z;if(z>mx)mx=z});if(name=='SUM')return FN(s);if(name=='AVERAGE'){if(!nums.length)TH(DV);return FN(s/nums.length)}return nums.length?name=='MIN'?mn:mx:0;
case 'COUNT':
CK(1,99);cnt=0;EA(rc=>{for(const v of rc)if(isN(v))cnt++},a=>{try{const v=EV(a);if(isN(v)||isB(v))cnt++;else if(isS(v)&&NR.test(v.trim()))cnt++}catch(e){}});return cnt;
case 'IF':
CK(2,3);return TB(EV(A))?EV(B):n===3?EV(C):false;
case 'VLOOKUP':
CK(3,4);val=EV(A);if(val===null)TH(NA);dims=RD(B);if(!dims)TH(VL);col=TI(EV(C));approx=n===4?TB(EV(D)):true;if(col<1)TH(VL);if(col>dims[0])TH(RF);idx=LK(val,RC(B[0]=='g'?['g',B[1],B[2],B[1],B[4]]:B),approx?1:0);if(idx<0)TH(NA);return GX(RA(B,idx+1,col));
case 'INDEX':
CK(2,3);dims=RD(A);if(!dims)TH(VL);x=TI(EV(B));if(n===3){row=x;col=TI(EV(C))}else if(dims[1]===1&&dims[0]>1){row=1;col=x}else{row=x;col=1}if(row<1||col<1)TH(VL);if(row>dims[1]||col>dims[0])TH(RF);return GX(RA(A,row,col));
case 'MATCH':
CK(2,3);val=EV(A);if(val===null)TH(NA);dims=RD(B);if(!dims)TH(VL);type=n===3?Math.sign(TI(EV(C))):1;if(dims[0]>1&&dims[1]>1)TH(NA);idx=LK(val,RC(B),type);if(idx<0)TH(NA);return idx+1;
case 'CONCAT':
CK(1,99);out='';EA(rc=>{for(const v of rc){GX(v);out+=TT(v)}},a=>out+=TT(EV(a)));return out;
case 'LEFT':case 'RIGHT':
CK(1,2);t=TT(EV(A));cnt=n===2?TI(EV(B)):1;if(cnt<0)TH(VL);return name=='LEFT'?t.slice(0,cnt):cnt===0?'':t.slice(-cnt);
case 'LEN':
CK(1,1);return TT(EV(A)).length;
case 'DATE':
CK(3,3);y=TI(EV(A));mo=TI(EV(B));d=TI(EV(C));if(y<1900||y>9999)TH(NU);s=(Date.UTC(y,mo-1,d)-D0)/864e5;if(s<61||s>2958465)TH(NU);return s;
case 'YEAR':case 'MONTH':case 'DAY':
CK(1,1);s=Math.floor(TN(EV(A)));if(s<61||s>2958465)TH(NU);dt=new Date(D0+s*864e5);return name=='YEAR'?dt.getUTCFullYear():name=='MONTH'?dt.getUTCMonth()+1:dt.getUTCDate();
default:TH(NM)}}
const FM=v=>X(v)?v.e:v===null?'0':isN(v)?''+v:isS(v)?JSON.stringify(v):v?'TRUE':'FALSE';
return order.map(([k,r])=>r+'\t'+FM(CV(k))+'\n').join('')}
R(I).sort().forEach(id=>{M(J(O,id),{recursive:true});W(J(O,id,'values.txt'),SV(F(J(I,id,'workbook.txt'),'utf8')))});
