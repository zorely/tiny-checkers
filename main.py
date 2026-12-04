import json,os,urllib.request as u
E=os.environ['MAKEFUN_ENV_URL']
def P(p,b):
 r=u.Request(E+p,data=json.dumps(b).encode(),headers={'content-type':'application/json'})
 try:
  with u.urlopen(r) as x:return json.load(x)
 except Exception:return {}
S=[];J=[]
for i in range(32):
 r=i>>2;f=(i&3)*2+(r&1)
 for a,b in((-1,1),(1,1),(-1,-1),(1,-1)):
  x=f+a;y=r+b;S.append(y*4+(x-(y&1))//2 if 0<=x<8 and 0<=y<8 else -1)
  x=f+2*a;y=r+2*b;J.append(y*4+(x-(y&1))//2 if 0<=x<8 and 0<=y<8 else -1)
MP=[0]*32;KP=[0]*32
for i in range(32):
 r=i>>2;f=(i&3)*2+(r&1);m=[0,0,2,4,7,11,16,0][r]
 if 2<=r<=5 and 2<=f<=5:m+=3
 if f==0 or f==7:m-=1
 if r==0:m+=8 if f in(2,6) else 4 if f==4 else 0
 MP[i]=m;c=min(f,7-f)+min(r,7-r);KP[i]=3*c-6
def ix(n):
 f=ord(n[0])-97;r=int(n[1])-1;return r*4+(f-(r&1))//2
def jp(s,f,kg,oc,th,tk,sd,cr,mv):
 an=0;d0=0 if kg else 2*sd;d1=3 if kg else 2*sd+1
 for d in range(d0,d1+1):
  l=J[s*4+d]
  if l<0 or oc>>l&1:continue
  m=S[s*4+d]
  if not th>>m&1:continue
  an=1;t=tk|1<<m
  if not kg and cr>>l&1:mv.append((f|l<<5|1024,t))
  else:jp(l,f,kg,oc&~(1<<m),th&~(1<<m),t,sd,cr,mv)
 if not an and tk:mv.append((f|s<<5,tk))
def gen(B,W,K,sd):
 us=B if sd==0 else W;th=W if sd==0 else B;oc=B|W;cr=0xF0000000 if sd==0 else 15;mv=[]
 u=us
 while u:
  b=u&-u;s=b.bit_length()-1;u&=u-1;jp(s,s,K>>s&1,oc&~(1<<s),th,0,sd,cr,mv)
 if mv:return mv
 u=us
 while u:
  b=u&-u;s=b.bit_length()-1;u&=u-1;kg=K>>s&1;d0=0 if kg else 2*sd;d1=3 if kg else 2*sd+1
  for d in range(d0,d1+1):
   t=S[s*4+d]
   if t>=0 and not oc>>t&1:mv.append((s|t<<5|(1024 if not kg and cr>>t&1 else 0),0))
 return mv
def mk(B,W,K,sd,m,c):
 f=m&31;t=m>>5&31;w=m>>10&1
 if sd==0:W&=~c;B^=1<<f|1<<t
 else:B&=~c;W^=1<<f|1<<t
 K&=~c
 if K>>f&1:K^=1<<f|1<<t
 elif w:K|=1<<t
 return B,W,K,sd^1
def ev(B,W,K,sd):
 a=0;p=0
 for X,g in((B,1),(W,-1)):
  b=X
  while b:
   x=b&-b;s=x.bit_length()-1;b&=b-1;t=s if g>0 else 31-s
   if K>>s&1:a+=160*g;p+=KP[t]*g
   else:a+=100*g;p+=MP[t]*g
 s=a+p+a*(24-(B|W).bit_count())//96
 return s if sd==0 else -s
TT={};KL=[0]*128;HI=[0]*2048;ND=[0];AB=[0]
def ab(B,W,K,sd,q,g,dep,al,be,pl):
 ND[0]+=1
 if ND[0]>16000:AB[0]=1;return 0
 if q>=40 or g>=400:return 0
 k=B|W<<32|K<<64|sd<<96|q<<97
 e=TT.get(k)
 if e and e[0]>=dep:
  s=e[1]
  if e[2]==0:return s
  if e[2]==1 and s>=be:return s
  if e[2]==2 and s<=al:return s
 mv=gen(B,W,K,sd)
 if not mv:return -99999+pl
 if dep<=0 and mv[0][1]==0:return ev(B,W,K,sd)
 tm=-1;tc=0
 if e:tm=e[3];tc=e[4]
 def ky(mc):
  m,c=mc
  if m==tm and c==tc:return 999999
  if c:return 9999+c.bit_count()*100+(500 if m>>10&1 else 0)
  if m==KL[pl]:return 5000
  return HI[sd*1024+(m&1023)]+(100 if m>>10&1 else 0)
 mv.sort(key=ky,reverse=True)
 a0=al;bs=-999999;bm=mv[0][0];bc=mv[0][1]
 for m,c in mv:
  B2,W2,K2,s2=mk(B,W,K,sd,m,c)
  s=-ab(B2,W2,K2,s2,0 if c else q+1,g+1,dep-1,-be,-al,pl+1)
  if AB[0]:return 0
  if s>bs:bs=s;bm=m;bc=c
  if s>al:al=s
  if al>=be:
   if not c and not m>>10&1:KL[pl]=m;HI[sd*1024+(m&1023)]+=dep*dep+1
   break
 TT[k]=(dep,bs,1 if bs>=be else 2 if bs<=a0 else 0,bm,bc)
 return bs
def root(B,W,K,sd,q,g,lg):
 mv=gen(B,W,K,sd);pm=[]
 for t in lg:
  f=ix(t[:2]);e=ix(t[-2:])
  for m,c in mv:
   if m&31==f and m>>5&31==e:pm.append([m,c,t,0]);break
 if len(pm)<2:return pm[0][2] if pm else lg[0]
 ND[0]=0;AB[0]=0;bs=pm[0]
 for d in range(1,11):
  al=-999999
  for r in pm:
   m,c,t,_=r
   B2,W2,K2,s2=mk(B,W,K,sd,m,c)
   s=-ab(B2,W2,K2,s2,0 if c else q+1,g+1,d-1,-999999,-al,1)
   if AB[0]:return bs[2]
   r[3]=s
   if s>al:al=s;bs=r
  pm.sort(key=lambda x:-x[3])
  if al>=99871:break
 return bs[2]
while True:
 g=P('/game',{})
 if g.get('status')=='done':break
 while g.get('status')=='your_move':
  pos=g['position'].split();B=W=K=0
  for i,ch in enumerate(pos[0]):
   if ch in'bB':B|=1<<i
   if ch in'wW':W|=1<<i
   if ch in'BW':K|=1<<i
  sd=0 if pos[1]=='b' else 1;q=int(pos[2])
  mv=root(B,W,K,sd,q,g.get('plies',0),g['legal_moves'])
  r=P('/move',{'game':g['game'],'move':mv})
  if not r or r.get('status') not in('your_move','over'):
   r=P('/move',{'game':g['game'],'move':g['legal_moves'][0]})
   if not r:break
  g=r
