import Target

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} {G : SimpleGraph V} {x y : V} {l : ℕ}
structure Route (G : SimpleGraph V) (x y : V) (l : ℕ) where
  v : ℕ → V
  start : v 0 = x
  stop : v l = y
  edge : ∀ i, i < l → G.Adj (v i) (v (i+1))
  inj : ∀ i j, i ≤ l → j ≤ l → v i = v j → i = j

def ofWalk (w : G.Walk x y) (h : w.IsPath) : Route G x y w.length where
  v := w.getVert
  start := by simp
  stop := by simp
  edge _ hi := w.adj_getVert_succ hi
  inj _ _ hi hj e := h.getVert_injOn hi hj e

theorem toWalk (p : Route G x y l) : l ∈ pathLengths G x y := by
  suffices ∃ w : G.Walk x y, w.IsPath ∧ w.length = l ∧
      ∀ z ∈ w.support, ∃ i ≤ l, p.v i = z by
    obtain ⟨w,a,b,_⟩ := this
    exact ⟨w,a,b⟩
  induction l generalizing x with
  | zero =>
    have e : x = y := p.start.symm.trans p.stop
    subst x
    exact ⟨.nil,by simp,rfl,by simpa using p.start⟩
  | succ l ih =>
    let t : Route G (p.v 1) y l :=
      ⟨fun i => p.v (i+1),rfl,p.stop,fun i hi => p.edge (i+1) (by omega),
        fun i j hi hj e => Nat.succ.inj (p.inj _ _ (by omega) (by omega) e)⟩
    obtain ⟨w,a,b,c⟩ := ih t
    have h : G.Adj x (p.v 1) := by simpa only [p.start] using p.edge 0 (by omega)
    refine ⟨.cons h w,?_,by simp [b],?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨a,fun hx => ?_⟩
      obtain ⟨i,hi,e⟩ := c x hx
      have := p.inj (i+1) 0 (by omega) (by omega) (e.trans p.start.symm)
      omega
    · intro z hz
      simp only [Walk.support_cons,List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨0,by omega,p.start⟩
      obtain ⟨i,hi,e⟩ := c z hz
      exact ⟨i+1,by omega,e⟩
end Detour
namespace Detour
open SimpleGraph AlsinaiAhmed41
variable {V : Type*} {G : SimpleGraph V} {x y : V} {l : ℕ}
theorem capacity (p : Route G x y l) (s : Finset V) (h : ∀ i ≤ l, p.v i ∈ s) :
    l+1 ≤ s.card := by
  let f : Fin (l+1) → ↥s := fun i => ⟨p.v i,h i (by omega)⟩
  have hf : Function.Injective f := by
    intro i j e
    exact Fin.ext (p.inj i j (by omega) (by omega) (congrArg Subtype.val e))
  simpa using Fintype.card_le_of_injective f hf

variable [Fintype V]
theorem lengths_lt (h : l ∈ pathLengths G x y) : l < Fintype.card V := by
  obtain ⟨w,a,rfl⟩ := h
  simpa using capacity (ofWalk w a) Finset.univ (by simp)

theorem lower (p : Route G x y l) (hne : x ≠ y) : l ≤ detourDistance G x y := by
  classical
  rw [detourDistance,ite_eq_right hne]
  exact le_csSup ⟨Fintype.card V,fun _ h => (lengths_lt h).le⟩ (toWalk p)

theorem attained (p : Route G x y l) (hne : x ≠ y) :
    Nonempty (Route G x y (detourDistance G x y)) := by
  classical
  rw [detourDistance,ite_eq_right hne]
  have h := Nat.sSup_mem (s := pathLengths G x y) ⟨l,toWalk p⟩
    ⟨Fintype.card V, fun _ e => (lengths_lt e).le⟩
  obtain ⟨w,a,b⟩ := h
  rw [← b]
  exact ⟨ofWalk w a⟩
end Detour

namespace Detour
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {x y z w : V} {l m : ℕ}
def Route.rev (p : Route G x y l) : Route G y x l where
  v i := p.v (l-i)
  start := by simpa using p.stop
  stop := by simpa using p.start
  edge i h := by
    have e := (p.edge (l-(i+1)) (by omega)).symm
    rwa [show l-(i+1)+1=l-i by omega] at e
  inj i j hi hj e := by
    have := p.inj (l-i) (l-j) (by omega) (by omega) e
    omega

def Route.join (p : Route G x y l) (q : Route G z w m) (a : G.Adj y z)
    (dis : ∀ i j, i ≤ l → j ≤ m → p.v i ≠ q.v j) : Route G x w (l+1+m) where
  v i := if i ≤ l then p.v i else q.v (i-(l+1))
  start := by simp [p.start]
  stop := by rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,q.stop]
  edge i h := by
    split <;> split
    · exact p.edge i (by omega)
    · have e : i=l := by omega
      subst i
      simpa [p.stop,q.start] using a
    · omega
    · rw [show i+1-(l+1)=i-(l+1)+1 by omega]
      exact q.edge _ (by omega)
  inj i j hi hj e := by
    split at e <;> split at e
    · exact p.inj _ _ (by omega) (by omega) e
    · exact (dis i (j-(l+1)) (by omega) (by omega) e).elim
    · exact (dis j (i-(l+1)) (by omega) (by omega) e.symm).elim
    · have := q.inj (i-(l+1)) (j-(l+1)) (by omega) (by omega) e
      omega
end Detour

open SimpleGraph
namespace Detour
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}
structure Circle (G : SimpleGraph V) (n : ℕ) where
  v : ℤ → V
  period : ∀ i, v (i+n) = v i
  edge : ∀ i, G.Adj (v i) (v (i+1))
  inj : ∀ i j : ℤ, i < j+n → j < i+n → v i = v j → i = j

def Circle.turn (c : Circle G n) (k : ℤ) : Circle G n where
  v i := c.v (k+i)
  period i := by rw [← add_assoc,c.period]
  edge i := by rw [← add_assoc]; exact c.edge _
  inj i j a b e := by
    have := c.inj (k+i) (k+j) (by omega) (by omega) e
    omega

def Circle.flip (c : Circle G n) (k : ℤ) : Circle G n where
  v i := c.v (k-i)
  period i := by
    rw [← c.period (k-(i+n))]
    congr 1
    omega
  edge i := by
    have h := (c.edge (k-(i+1))).symm
    rwa [show k-(i+1)+1=k-i by omega] at h
  inj i j a b e := by
    have := c.inj (k-i) (k-j) (by omega) (by omega) e
    omega

theorem circle [Fintype V] [DecidableEq V] (h : G.IsHamiltonian) (hn : 5 ≤ Fintype.card V) :
    Nonempty (Circle G (Fintype.card V)) := by
  obtain ⟨a,p,hp⟩ := h (by omega)
  have eq := hp.length_eq
  let m : ℤ := Fintype.card V
  have hm : 0 < m := by unfold m; omega
  let f := fun i : ℤ => (i % m).toNat
  have small (i : ℤ) : f i < p.length := by
    have hlt := Int.emod_lt_of_pos i hm
    unfold f; have me : m = p.length := by unfold m; rw [eq]
    omega
  refine ⟨⟨fun i => p.getVert (f i),?_,?_,?_⟩⟩
  · intro i
    simp [f,m]
  · intro i
    have t := p.adj_getVert_succ (small i)
    have e : (i+1)%m=(i%m+1)%m := by rw [Int.emod_add_emod]
    have z := Int.emod_nonneg i hm.ne'
    have u := Int.emod_lt_of_pos i hm
    by_cases b : i%m+1 < m
    · rw [Int.emod_eq_of_lt (by omega) b] at e
      rwa [show f (i+1) = f i+1 by unfold f; omega]
    · have b' : i%m+1=m := by omega
      rw [b',Int.emod_self] at e
      rw [show f i+1=p.length by unfold f; have me : m = p.length := (by unfold m; rw [eq]); omega] at t
      rw [show f (i+1)=0 by unfold f; omega]
      simpa using t
  · intro i j hi hj e
    have u := hp.isCycle.getVert_injOn' (show f i ≤ p.length - 1 by have := small i; omega)
      (show f j ≤ p.length - 1 by have := small j; omega) e
    have a := Int.emod_nonneg i hm.ne'
    have b := Int.emod_nonneg j hm.ne'
    have z : i%m=j%m := by unfold f at u; omega
    have d : (i-j)%m=0 := by rw [Int.sub_emod,z,sub_self,Int.zero_emod]
    have md : m ∣ (i-j) := Int.dvd_of_emod_eq_zero d
    have bd : -(m) < i-j ∧ i-j < m := by unfold m; omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs md (by omega)
    omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}
def Circle.arc (c : Circle G n) (a b : ℤ) (hab : a ≤ b) (hl : b < a+n) :
    Route G (c.v a) (c.v b) (b-a).toNat where
  v i := c.v (a+i)
  start := by simp
  stop := by congr 1; omega
  edge i _ := by push_cast; rw [← add_assoc]; exact c.edge _
  inj i j hi hj e := by
    have := c.inj (a+i) (a+j) (by omega) (by omega) e
    omega

theorem Circle.long [Fintype V] (c : Circle G n) (a b : ℤ) (hab : a < b) (hl : b < a+n) :
    n ≤ (b-a).toNat + detourDistance G (c.v a) (c.v b) := by
  have e : c.v a ≠ c.v b := fun eq => by
    have := c.inj a b (by omega) hl eq
    omega
  have q := (c.arc b (a+n) (by omega) (by omega)).rev
  rw [c.period] at q
  have := lower q e
  omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
noncomputable def defic (G : SimpleGraph V) (x y : V) :=
  Fintype.card V - detourDistance G x y

theorem smallD (hne : x ≠ y) : detourDistance G x y < Fintype.card V := by
  classical
  rw [detourDistance,ite_eq_right hne]
  by_cases a : (pathLengths G x y).Nonempty
  · exact lengths_lt (Nat.sSup_mem a ⟨Fintype.card V,fun _ e => (lengths_lt e).le⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp a,csSup_empty]
    exact Fintype.card_pos_iff.mpr ⟨x⟩

theorem distinct {S : Finset V} (h : IsDDD G S) (hx : x ∉ S) :
    Set.InjOn (defic G x) (↑S) := by
  intro u hu v hv e
  change u ∈ S at hu
  change v ∈ S at hv
  have a := smallD (G:=G) (show x ≠ u from fun t => hx (t.symm ▸ hu))
  have b := smallD (G:=G) (show x ≠ v from fun t => hx (t.symm ▸ hv))
  unfold defic at e
  by_contra ne
  exact h.2.2 x hx u hu v hv ne (by omega)
end Detour

namespace Detour
theorem gap {r s g : ℕ} (hr : 0 < r) (hs : 0 < s) (hg : 0 < g)
    (h : ∀ a b : ℕ, 0 < a → 0 < b → a + b = g + 1 →
      ∃ d : Fin (r+s) → ℕ, Function.Injective d ∧
      ∀ i, 0 < d i ∧ d i ≤ if i.val < r then a + i.val else b + (i.val-r)) :
    r+s ≤ g := by
  by_contra! bad
  let a := min s g
  let b := g + 1 - a
  obtain ⟨d,hd,le⟩ := h a b (by unfold a; omega)
    (by unfold b a; omega) (by unfold b a; omega)
  let f : Fin (r+s) → Fin (r+s-1) := fun i =>
    ⟨d i - 1, by
      have e := le i
      unfold b a at e
      split at e <;> omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hd
    have e := congrArg Fin.val hij
    change d i - 1 = d j - 1 at e
    have := (le i).1
    have := (le j).1
    omega
  have hf' := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hf'
  omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
theorem oneSide (c : Circle G (Fintype.card V)) (a b : ℤ) (ha : c.v a ∉ S) (hb : c.v b ∈ S)
    (ab : a < b+(Fintype.card V)) (ba : b < a+(Fintype.card V)) :
    0 < defic G (c.v a) (c.v b) ∧ (defic G (c.v a) (c.v b) : ℤ) ≤ |a-b| := by
  have ne : c.v a ≠ c.v b := fun e => ha (e.symm ▸ hb)
  have q := smallD (G:=G) ne
  unfold defic
  rcases lt_trichotomy a b with l|l|l
  · have := c.long a b l ba
    rw [abs_of_nonpos (by omega)]
    omega
  · exact (ne (congrArg _ l)).elim
  · have t := (c.arc a (b+(Fintype.card V)) (by omega) (by omega))
    rw [c.period] at t
    have := lower t ne
    rw [abs_of_nonneg (by omega)]
    omega

theorem gapBound (c : Circle G (Fintype.card V)) (h : IsDDD G S)
    (u : ℤ) (r s g : ℕ) (hr : 0 < r) (hs : 0 < s) (hg : 0 < g)
    (hn : r+g+s ≤ (Fintype.card V))
    (L : ∀ i : ℤ, u-r < i → i ≤ u → c.v i ∈ S)
    (R : ∀ i : ℤ, u+g < i → i ≤ u+g+s → c.v i ∈ S)
    (E : ∀ i : ℤ, u < i → i ≤ u+g → c.v i ∉ S) : r+s ≤ g := by
  apply gap hr hs hg
  intro a b ha hb e
  let f := fun i : Fin (r+s) => if i.val < r then u-i.val else u+g+1+(i.val-(r:ℤ))
  have mem (i) : c.v (f i) ∈ S := by
    unfold f
    split
    · exact L _ (by omega) (by omega)
    · exact R _ (by omega) (by omega)
  have out := E (u+a) (by omega) (by omega)
  refine ⟨fun i => defic G (c.v (u+a)) (c.v (f i)),?_,?_⟩
  · intro i j hij
    have eq := distinct h out (mem i) (mem j) hij
    have bounds (i) : u-r < f i ∧ f i ≤ u+g+s := by unfold f; split <;> omega
    have bi := bounds i
    have bj := bounds j
    have val := c.inj (f i) (f j) (by omega) (by omega) eq
    apply Fin.ext
    unfold f at val
    split at val <;> split at val <;> omega
  · intro i
    have z := oneSide c _ _ out (mem i) (by unfold f; split <;> omega)
      (by unfold f; split <;> omega)
    refine ⟨z.1,?_⟩
    have := z.2
    rw [abs_eq_max_neg] at this
    by_cases e : i.val < r
    · simp only [f,e,ite_true] at this ⊢; omega
    · simp only [f,e,ite_false] at this ⊢; omega
end Detour

open SimpleGraph
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
theorem window (c : Circle G (Fintype.card V)) (a : ℤ) (v : V) :
    ∃ i : ℤ, a ≤ i ∧ i < a+(Fintype.card V) ∧ c.v i = v := by
  let f : Fin (Fintype.card V) → V := fun i => c.v (a+i)
  have hi : Function.Injective f := by
    intro i j e
    have := c.inj (a+i) (a+j) (by omega) (by omega) e
    exact Fin.ext (by omega)
  have hs := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simp⟩
  obtain ⟨i,rfl⟩ := hs.2 v
  exact ⟨a+i,by omega,by omega,rfl⟩

structure Block (c : Circle G (Fintype.card V)) (S : Finset V) (a b : ℤ) : Prop where
  lt : a < b
  left : c.v (a-1) ∉ S
  right : c.v b ∉ S
  mem : ∀ i, a ≤ i → i < b → c.v i ∈ S

theorem getBlock (c : Circle G (Fintype.card V)) (proper : S ≠ Finset.univ)
    (i : ℤ) (hi : c.v i ∈ S) : ∃ a b, Block c S a b ∧ a ≤ i ∧ i < b := by
  classical
  have ex : ∃ v, v ∉ S := by
    by_contra! bad
    exact proper (Finset.eq_univ_of_forall bad)
  obtain ⟨v,hv⟩ := ex
  obtain ⟨l,hl,hl',el⟩ := window c (i-(Fintype.card V)) v
  obtain ⟨r,hr,hr',er⟩ := window c (i+1) v
  let L := (Finset.Icc l i).filter fun j => c.v j ∉ S
  let R := (Finset.Icc i r).filter fun j => c.v j ∉ S
  have hL : L.Nonempty := ⟨l,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,by rwa [el]⟩⟩
  have hR : R.Nonempty := ⟨r,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,by rwa [er]⟩⟩
  let x := L.max' hL
  let y := R.min' hR
  have hx := Finset.mem_filter.mp (show x ∈ L from L.max'_mem _)
  have hy := Finset.mem_filter.mp (show y ∈ R from R.min'_mem _)
  have xl := Finset.mem_Icc.mp hx.1
  have yr := Finset.mem_Icc.mp hy.1
  have xi : x ≠ i := fun e => hx.2 (e.symm ▸ hi)
  have yi : y ≠ i := fun e => hy.2 (e.symm ▸ hi)
  refine ⟨x+1,y,⟨by omega,by simpa using hx.2,hy.2,?_⟩,by omega,by omega⟩
  intro j hj hj'
  by_contra h
  by_cases e : j ≤ i
  · have : j ≤ x := L.le_max' j (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,e⟩,h⟩)
    omega
  · have : y ≤ j := R.min'_le j (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
    omega
end Detour

namespace Detour
open SimpleGraph AlsinaiAhmed41
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {a b d e : ℤ}

theorem blockWidth (x : Block c S a b) : b < a+(Fintype.card V) := by


  have hn : 0 < (Fintype.card V) := Fintype.card_pos_iff.mpr ⟨c.v a⟩
  by_contra! bad
  have q := x.mem (a-1+(Fintype.card V)) (by omega) (by omega)
  rw [c.period] at q
  exact x.left q

theorem separate (h : IsDDD G S) (x : Block c S a b)
    (y : Block c S d e) (ad : a < d) (da : d < a+(Fintype.card V)) :
    b+(b-a) ≤ d-(e-d) := by
  classical
  have xl := x.lt
  have yl := y.lt
  have bd : b < d := by
    by_contra! bad
    exact y.left (x.mem (d-1) (by omega) (by omega))
  have ea : e ≤ a+(Fintype.card V)-1 := by
    by_contra! bad
    have q := y.mem (a-1+(Fintype.card V)) (by omega) (by omega)
    rw [c.period] at q
    exact x.left q
  let T := (Finset.Ico b (d+1)).filter fun i => c.v i ∈ S
  have ht : T.Nonempty := ⟨d,Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,y.mem _ le_rfl yl⟩⟩
  let u := T.min' ht
  have hu := Finset.mem_filter.mp (show u ∈ T from T.min'_mem ht)
  have bu := Finset.mem_Ico.mp hu.1
  have ne : b ≠ u := fun eq => x.right (eq.symm ▸ hu.2)
  obtain ⟨i,j,z,iu,uj⟩ := getBlock c h.2.1 u hu.2
  have clear (k : ℤ) (bk : b ≤ k) (ku : k < u) : c.v k ∉ S := by
    intro hk
    have : u ≤ k := T.min'_le k (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨bk,by omega⟩,hk⟩)
    omega
  have eq : i = u := by
    by_contra bad
    exact clear (u-1) (by omega) (by omega) (z.mem _ (by omega) (by omega))
  subst i
  have je : j ≤ e := by
    by_contra! bad
    exact y.right (z.mem e (by omega) (by omega))
  have left := gapBound c h (b-1) (b-a).toNat (j-u).toNat (u-b).toNat
    (by omega) (by omega) (by omega) (by omega)
    (fun k l r => x.mem k (by omega) (by omega))
    (fun k l r => z.mem k (by omega) (by omega))
    (fun k l r => clear k (by omega) (by omega))
  by_cases ud : u=d
  · have je' : e ≤ j := by
      by_contra! bad
      exact z.right (y.mem j (by omega) (by omega))
    omega
  have jd : j < d := by
    by_contra! bad
    exact y.left (z.mem (d-1) (by omega) (by omega))
  let U := (Finset.Ico u d).filter fun k => c.v k ∈ S
  have hU : U.Nonempty := ⟨u,Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,hu.2⟩⟩
  let v := U.max' hU
  have hv := Finset.mem_filter.mp (show v ∈ U from U.max'_mem hU)
  have uv := Finset.mem_Ico.mp hv.1
  have vd : v ≠ d-1 := fun eq => y.left (eq ▸ hv.2)
  have right := gapBound c h v 1 (e-d).toNat (d-v-1).toNat
    (by omega) (by omega) (by omega) (by omega)
    (fun k l r => by have : k = v := by omega
                     subst k; exact hv.2)
    (fun k l r => y.mem k (by omega) (by omega))
    (fun k l r hk => by
      have : k ≤ v := U.le_max' k (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hk⟩)
      omega)
  omega
end Detour

namespace Detour
open SimpleGraph AlsinaiAhmed41
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {a b d e : ℤ}
theorem Block.shift {c : Circle G (Fintype.card V)} (x : Block c S a b) : Block c S (a+(Fintype.card V)) (b+(Fintype.card V)) := by
  refine ⟨by have := x.lt; omega,?_,by rw [c.period]; exact x.right,?_⟩
  · rw [show a+(Fintype.card V)-1=a-1+(Fintype.card V) by omega,c.period]
    exact x.left
  intro i l r
  have t := x.mem (i-(Fintype.card V)) (by omega) (by omega)
  rw [← c.period (i-(Fintype.card V)),sub_add_cancel] at t
  exact t

theorem Block.prev {c : Circle G (Fintype.card V)} (x : Block c S a b) : Block c S (a-(Fintype.card V)) (b-(Fintype.card V)) := by
  refine ⟨by have := x.lt; omega,?_,?_,?_⟩
  · rw [← c.period (a-(Fintype.card V)-1),show a-(Fintype.card V)-1+(Fintype.card V)=a-1 by omega]
    exact x.left
  · rw [← c.period (b-(Fintype.card V)),sub_add_cancel]
    exact x.right
  intro i l r
  rw [← c.period i]
  exact x.mem _ (by omega) (by omega)

def SpreadPos (a b i : ℤ) (j : Fin 3) := i + ((j.val:ℤ)-1)*(b-a)

theorem spread_range (j : Fin 3) (h : a ≤ d) (k : d < b) :
    a-(b-a) ≤ SpreadPos a b d j ∧ SpreadPos a b d j < b+(b-a) := by
  fin_cases j <;> norm_num [SpreadPos] <;> omega

theorem spread_uniq (i j : Fin 3) (ha : a ≤ d) (hb : d < b)
    (hc : a ≤ e) (hd : e < b) (eq : SpreadPos a b d i = SpreadPos a b e j) :
    d=e ∧ i=j := by
  fin_cases i <;> fin_cases j <;> norm_num [SpreadPos] at * <;> omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {a b d e : ℤ}

theorem blocks_order (h : IsDDD G S) (x : Block c S a b) (y : Block c S d e)
    (ad : a < d) (da : d < a+(Fintype.card V)) :
    b+(b-a) ≤ d-(e-d) ∧ e+(e-d) ≤ a+(Fintype.card V)-(b-a) := by
  have t := separate h y x.shift da (by omega)
  exact ⟨separate h x y ad da, by omega⟩

theorem normalized (c : Circle G (Fintype.card V)) (h : IsDDD G S) (v : ↥S) :
    ∃ a b i, Block c S a b ∧ 0 ≤ a ∧ a < (Fintype.card V) ∧ a ≤ i ∧ i < b ∧ c.v i = v.val := by
  obtain ⟨i,hi,hi',ei⟩ := window c 0 v
  obtain ⟨a,b,x,l,r⟩ := getBlock c h.2.1 i (by rw [ei]; exact v.property)
  by_cases z : 0 ≤ a
  · exact ⟨a,b,i,x,z,by omega,l,r,ei⟩
  have := blockWidth x
  exact ⟨a+(Fintype.card V),b+(Fintype.card V),i+(Fintype.card V),x.shift,by omega,by omega,by omega,by omega,by rw [c.period,ei]⟩

theorem noOverlap (h : IsDDD G S) (x : Block c S a b) (y : Block c S d e)
    (ad : a < d) (da : d < a+(Fintype.card V)) {i j : ℤ} (ia : a ≤ i) (ib : i < b)
    (jd : d ≤ j) (je : j < e) (k t : Fin 3) :
    c.v (SpreadPos a b i k) ≠ c.v (SpreadPos d e j t) := by
  intro eq
  have p := blocks_order h x y ad da
  have q := spread_range k ia ib
  have u := spread_range t jd je
  have := c.inj _ _ (by omega) (by omega) eq
  omega

theorem big (c : Circle G (Fintype.card V)) (h : IsDDD G S) (hn : (Fintype.card V) < 3*S.card) :
    ∃ a b, Block c S a b ∧ 0 ≤ a ∧ a < (Fintype.card V) ∧ ((Fintype.card V):ℤ) < 3*(b-a) := by
  classical
  by_contra! no
  choose a b i z using normalized c h
  let f : ↥S × Fin 3 → V := fun u => c.v (SpreadPos (a u.1) (b u.1) (i u.1) u.2)
  have hf : Function.Injective f := by
    rintro ⟨v,k⟩ ⟨w,t⟩ eq
    obtain ⟨x,la,ua,ia,ib,ei⟩ := z v
    obtain ⟨y,ld,ud,jd,je,ej⟩ := z w
    change c.v (SpreadPos (a v) (b v) (i v) k) = c.v (SpreadPos (a w) (b w) (i w) t) at eq
    rcases lt_trichotomy (a v) (a w) with l|l|l
    · exact (noOverlap h x y l (by omega) ia ib jd je k t eq).elim
    · rw [← l] at y jd eq
      have endEq : b v = b w := by
        rcases lt_trichotomy (b v) (b w) with g|g|g
        · exact (x.right (y.mem _ (by omega) g)).elim
        · exact g
        · exact (y.right (x.mem _ (by omega) g)).elim
      rw [← endEq] at je eq
      have bd := no _ _ x la ua
      have m := spread_range k ia ib
      have n := spread_range t jd je
      have same := c.inj _ _ (by omega) (by omega) eq
      obtain ⟨ij,kt⟩ := spread_uniq k t ia ib jd je same
      exact Prod.ext (Subtype.ext (ei.symm.trans ((congrArg c.v ij).trans ej))) kt
    · exact (noOverlap h y x l (by omega) jd je ia ib t k eq.symm).elim
  have bound := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at bound
  omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
structure Segment (c : Circle G (Fintype.card V)) (S : Finset V) (r : ℕ) : Prop where
  ddd : IsDDD G S
  lo : 3 ≤ r
  hi : (Fintype.card V) < 3*r
  fit : 2*r ≤ (Fintype.card V)
  inside : ∀ i : ℤ, 1 ≤ i → i ≤ r → c.v i ∈ S
  outside : ∀ i : ℤ, r < i → i ≤ (Fintype.card V) → c.v i ∉ S

theorem onlyBlock (c : Circle G (Fintype.card V)) (h : IsDDD G S) (hn : (Fintype.card V) < 3*S.card)
    (many : 3 ≤ S.card) : ∃ (t : Circle G (Fintype.card V)) (r : ℕ), Segment t S r := by
  classical
  obtain ⟨a,b,x,_,_,z⟩ := big c h hn
  have l := x.lt
  have w := blockWidth x
  let r := (b-a).toNat
  let t := c.turn (a-1)
  have inside (i : ℤ) (lo : 1 ≤ i) (hi : i ≤ r) : t.v i ∈ S := by
    change c.v (a-1+i) ∈ S
    exact x.mem _ (by omega) (by omega)
  have outside (i : ℤ) (lo : r < i) (hi : i ≤ (Fintype.card V)) : t.v i ∉ S := by
    change c.v (a-1+i) ∉ S
    intro mem
    obtain ⟨d,e,y,L,R⟩ := getBlock c h.2.1 _ mem
    have d' : a < d := by
      by_contra! bad
      exact x.right (y.mem b (by omega) (by omega))
    have eq := blocks_order h x y d' (by omega)
    have := y.lt
    omega
  have cover : S.card ≤ r := by
    have incl : S ⊆ (Finset.Icc (1:ℤ) r).image t.v := by
      intro v hv
      obtain ⟨i,il,iu,ie⟩ := window t 1 v
      have : i ≤ r := by
        by_contra! bad
        exact outside i bad (by omega) (ie.symm ▸ hv)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨il,this⟩,ie⟩
    have d := (Finset.card_le_card incl).trans Finset.card_image_le
    rw [Int.card_Icc] at d
    omega
  have fit : 2*r ≤ (Fintype.card V) := by
    by_contra! bad
    have o : t.v 0 ∉ S := by simpa [t,Circle.turn] using x.left
    let f : Fin r → Fin ((Fintype.card V)/2) := fun i =>
      ⟨defic G (t.v 0) (t.v (i.val+1))-1, by
        have m := inside (i.val+1) (by omega) (by omega)
        have p := oneSide t _ _ o m (by omega) (by omega)
        have k := oneSide t ((Fintype.card V):ℤ) _ (by rw [show t.v ((Fintype.card V):ℤ) = t.v 0 by simpa using t.period 0]; exact o) m (by omega) (by omega)
        rw [show t.v ((Fintype.card V):ℤ) = t.v 0 by simpa using t.period 0] at k
        rw [abs_of_nonpos (by omega)] at p
        rw [abs_of_nonneg (by omega)] at k
        omega⟩
    have inj : Function.Injective f := by
      intro i j eq
      have u := inside (i.val+1) (by omega) (by omega)
      have v := inside (j.val+1) (by omega) (by omega)
      have p := oneSide t _ _ o u (by omega) (by omega)
      have q := oneSide t _ _ o v (by omega) (by omega)
      have e := congrArg Fin.val eq
      simp only [f] at e
      have k := distinct h o u v (by omega)
      have := t.inj _ _ (by omega) (by omega) k
      exact Fin.ext (by omega)
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at this
    omega
  exact ⟨t,r,h,by omega,by omega,fit,inside,outside⟩
end Detour

namespace Detour
theorem forced (r : ℕ) (d : ℕ → ℕ)
    (h : Set.InjOn d (Set.Icc 1 r))
    (le : ∀ i, 1 ≤ i → i ≤ r → 1 ≤ d i ∧ d i ≤ i) :
    ∀ i, 1 ≤ i → i ≤ r → d i = i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hr
    obtain ⟨a,b⟩ := le i hi hr
    by_contra e
    have q := ih (d i) (by omega) a (by omega)
    exact e (h (Set.mem_Icc.mpr ⟨a,by omega⟩) (Set.mem_Icc.mpr ⟨hi,hr⟩) q)

theorem sum_runs {ι : Type} [Fintype ι] (p : Equiv.Perm ι) (g r : ι → ℕ)
    (le : ∀ i, r i + r (p i) ≤ g i) :
    3 * ∑ i, r i ≤ (∑ i, g i) + ∑ i, r i := by
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp p r] at q
  omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}
theorem Segment.zero (s : Segment c S r) : c.v 0 ∉ S := by
  have := s.lo
  have := s.fit
  have t := s.outside (Fintype.card V) (by omega) le_rfl
  rwa [show c.v ((Fintype.card V):ℤ)=c.v 0 by simpa using c.period 0] at t

theorem Segment.mirror (s : Segment c S r) : Segment (c.flip (r+1)) S r := by
  refine ⟨s.ddd,s.lo,s.hi,s.fit,?_,?_⟩
  · intro i l u
    exact s.inside ((r:ℤ)+1-i) (by omega) (by omega)
  intro i l u
  change c.v ((r:ℤ)+1-i) ∉ S
  rw [← c.period ((r:ℤ)+1-i)]
  exact s.outside _ (by omega) (by omega)

theorem Segment.exactD (s : Segment c S r) (i : ℤ) (l : 1 ≤ i) (u : i ≤ r) :
    (detourDistance G (c.v 0) (c.v i) : ℤ) = (Fintype.card V)-i := by
  have := s.fit
  have := s.lo
  let d := fun j : ℕ => defic G (c.v 0) (c.v j)
  have inj : Set.InjOn d (Set.Icc 1 r) := by
    intro a ha b hb e
    simp only [Set.mem_Icc] at ha hb
    have eq := distinct s.ddd s.zero (s.inside a (by omega) (by omega))
      (s.inside b (by omega) (by omega)) e
    have := c.inj _ _ (by omega) (by omega) eq
    omega
  have le (j : ℕ) (hj : 1 ≤ j) (jr : j ≤ r) : 1 ≤ d j ∧ d j ≤ j := by
    have t := oneSide c 0 j s.zero (s.inside j (by omega) (by omega)) (by omega) (by omega)
    rw [abs_of_nonpos (by omega)] at t
    unfold d
    omega
  have eq := forced r d inj le i.toNat (by omega) (by omega)
  unfold d defic at eq
  rw [Int.toNat_of_nonneg (by omega)] at eq
  omega
end Detour

namespace Detour
theorem chord (r i h : ℕ) (hi : 1 ≤ i) (hir : i < r) (hh : 1 ≤ h) (hhr : h < r)
    (paths : ∀ t, 1 ≤ t → t ≤ h → ∃ d : Fin r → ℕ, Function.Injective d ∧
      ∀ k, 1 ≤ d k ∧ d k ≤ if k.val+1 ≤ i then h-t+(k.val+1) else t+k.val-i) :
    False := by
  obtain ⟨d,hd,hk⟩ := paths (min i h) (by omega) (by omega)
  let f : Fin r → Fin (r-1) := fun k =>
    ⟨d k-1, by
      have q := hk k
      split at q <;> omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hd
    have e := congrArg Fin.val hij
    change d i - 1 = d j - 1 at e
    have := (hk i).1
    have := (hk j).1
    omega
  have q := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at q
  omega

theorem orient (r i h k : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) (hr : 3 ≤ r)
    (hn : h+k+r+1 < 3*r)
    (left : h+r+1-i ≤ h+k+1) (right : k+i ≤ h+k+1) :
    (i < r ∧ h < r) ∨ (1 < i ∧ k < r) := by omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}

theorem Segment.jump (s : Segment c S r) (i j k : ℤ)
    (hi : 1 ≤ i) (ik : i ≤ k) (kj : k < j) (jn : j ≤ (Fintype.card V)) (kr : k ≤ r)
    (adj : G.Adj (c.v i) (c.v j)) : 2*k+1 ≤ i+j := by
  let p := (c.arc j (Fintype.card V) jn (by omega)).rev
  let q := c.arc i k ik (by omega)
  have dis : ∀ a b, a ≤ (↑(Fintype.card V)-j).toNat → b ≤ (k-i).toNat → p.v a ≠ q.v b := by
    intro a b ha hb eq
    change c.v (j+↑((↑(Fintype.card V)-j).toNat-a)) = c.v (i+b) at eq
    have := c.inj _ _ (by omega) (by omega) eq
    omega
  have path := p.join q adj.symm dis
  rw [show c.v ((Fintype.card V):ℤ)=c.v 0 by simpa using c.period 0] at path
  have ne : c.v 0 ≠ c.v k := fun e => s.zero (e.symm ▸ s.inside k (by omega) kr)
  have len := lower path ne
  have exactLen := s.exactD k (by omega) kr
  omega

theorem Segment.internal (s : Segment c S r) (i j : ℤ)
    (hi : 1 ≤ i) (ij : i < j) (jr : j ≤ r) (adj : G.Adj (c.v i) (c.v j)) :
    j = i+1 := by
  have := s.fit
  have := s.jump i j (j-1) hi (by omega) (by omega) (by omega) (by omega) adj
  omega

theorem Segment.first (s : Segment c S r) (i : ℤ)
    (hi : 1 ≤ i) (ir : i ≤ r) (adj : G.Adj (c.v i) (c.v 0)) : i = 1 := by
  have := s.fit
  have e : G.Adj ((c.flip (r+1)).v ((r:ℤ)+1-i)) ((c.flip (r+1)).v (r+1)) := by
    simp [Circle.flip,adj]
  have := s.mirror.jump _ _ r (by omega) (by omega) (by omega) (by omega) le_rfl e
  omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}
theorem Segment.outer (s : Segment c S r) (i h : ℕ)
    (hi : 1 ≤ i) (ir : i < r) (hh : 1 ≤ h) (hr : h < r)
    (adj : G.Adj (c.v i) (c.v (-(h:ℤ)))) : False := by
  have fit := s.fit
  apply chord r i h hi ir hh hr
  intro t ht th
  let a := -(h:ℤ)+t
  have o : c.v a ∉ S := by
    rw [← c.period a]
    exact s.outside _ (by unfold a; omega) (by unfold a; omega)
  have mem (k : Fin r) := s.inside (k.val+1) (by omega) (by omega)
  refine ⟨fun k => defic G (c.v a) (c.v (k.val+1)),?_,?_⟩
  · intro k l e
    have eq := distinct s.ddd o (mem k) (mem l) e
    have := c.inj _ _ (by omega) (by omega) eq
    exact Fin.ext (by omega)
  intro k
  have ha : a = -(h:ℤ)+t := rfl
  have lo := oneSide c _ _ o (mem k) (by omega) (by omega)
  refine ⟨lo.1,?_⟩
  dsimp only
  split
  · rw [abs_of_nonpos (by omega)] at lo
    omega
  · let u := (k.val:ℤ)+1
    have he : u = (k.val:ℤ)+1 := rfl
    let p := c.arc a i (by omega) (by omega)
    let q := (c.arc (u-(Fintype.card V)) (-(h:ℤ)) (by omega) (by omega)).rev
    have dis : ∀ x y, x ≤ (↑i-a).toNat → y ≤ (-(h:ℤ)-(u-(Fintype.card V))).toNat →
        p.v x ≠ q.v y := by
      intro x y hx hy eq
      change c.v (a+x) = c.v (u-(Fintype.card V)+↑((-(h:ℤ)-(u-(Fintype.card V))).toNat-y)) at eq
      have := c.inj _ _ (by omega) (by omega) eq
      omega
    have path := p.join q adj dis
    rw [show c.v (u-(Fintype.card V)) = c.v u by rw [← c.period (u-(Fintype.card V)),sub_add_cancel]] at path
    have ne : c.v a ≠ c.v u := fun e => o (e.symm ▸ mem k)
    have len := lower path ne
    unfold defic
    unfold u at len
    omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}
theorem Segment.external (s : Segment c S r) (i j : ℤ)
    (hi : 1 ≤ i) (ir : i ≤ r) (jr : r+1 < j) (jn : j < (Fintype.card V))
    (adj : G.Adj (c.v i) (c.v j)) : False := by
  have f := s.fit
  have h := s.hi
  have m := s.lo
  have e : G.Adj (c.v i.toNat) (c.v (-↑((↑(Fintype.card V)-j).toNat))) := by
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
      ← c.period (-(↑(Fintype.card V)-j)),show -(↑(Fintype.card V)-j)+(Fintype.card V)=j by omega]
    exact adj
  have e' : G.Adj ((c.flip (r+1)).v ((r:ℤ)+1-i))
      ((c.flip (r+1)).v ((r:ℤ)+1-j+(Fintype.card V))) := by
    simp only [Circle.flip]
    rw [show (r:ℤ)+1-((r:ℤ)+1-i)=i by omega,
      show (r:ℤ)+1-((r:ℤ)+1-j+(Fintype.card V))=j-(Fintype.card V) by omega,← c.period (j-(Fintype.card V)),sub_add_cancel]
    exact adj
  have p := s.jump i j r hi ir (by omega) (by omega) le_rfl adj
  have q := s.mirror.jump _ _ r (by omega) (by omega) (by omega) (by omega) le_rfl e'
  by_cases good : i < r ∧ (Fintype.card V)-j < r
  · exact s.outer _ _ (by omega) (by omega) (by omega) (by omega) e
  apply s.mirror.outer ((r:ℤ)+1-i).toNat (j-r-1).toNat (by omega) (by omega)
    (by omega) (by omega)
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    show -(j-r-1)=(r:ℤ)+1-j by omega]
  simpa [Circle.flip] using adj

theorem Segment.rigid (s : Segment c S r) (i : ℤ)
    (hi : 1 ≤ i) (ir : i ≤ r) {v : V} (adj : G.Adj (c.v i) v) :
    v = c.v (i-1) ∨ v = c.v (i+1) := by
  obtain ⟨j,l,u,rfl⟩ := window c 0 v
  have := s.fit
  have := s.lo
  by_cases a : j=0
  · subst j
    exact Or.inl (congrArg c.v (by have := s.first _ hi ir adj; omega))
  by_cases b : j=(r:ℤ)+1
  · subst j
    have e : G.Adj ((c.flip (r+1)).v ((r:ℤ)+1-i)) ((c.flip (r+1)).v 0) := by
      simpa [Circle.flip] using adj
    have := s.mirror.first _ (by omega) (by omega) e
    exact Or.inr (congrArg c.v (by omega))
  by_cases d : j > (r:ℤ)+1
  · exact (s.external i j hi ir d (by omega) adj).elim
  rcases lt_trichotomy i j with ij|ij|ij
  · exact Or.inr (congrArg c.v (s.internal i j hi ij (by omega) adj))
  · exact (adj.ne (congrArg c.v ij)).elim
  · have := s.internal j i (by omega) ij ir adj.symm
    exact Or.inl (congrArg c.v (by omega))
end Detour

open SimpleGraph
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {x y : V} {l : ℕ}

def Avoid (S : Finset V) (p : Route G x y l) := ∀ i ≤ l, p.v i ∉ S

def lengths (G : SimpleGraph V) (S : Finset V) (x y : V) : Set ℕ :=
  {l | ∃ p : Route G x y l, Avoid S p}

noncomputable def far (G : SimpleGraph V) (S : Finset V) (x y : V) :=
  sSup (lengths G S x y)

theorem fits (h : l ∈ lengths G S x y) : l < (Fintype.card V) := by
  obtain ⟨p,_⟩ := h
  exact lengths_lt (toWalk p)

theorem far_lower (p : Route G x y l) (h : Avoid S p) : l ≤ far G S x y :=
  le_csSup (s:=lengths G S x y) ⟨(Fintype.card V),fun _ w => (fits w).le⟩ ⟨p,h⟩

theorem far_max (p : Route G x y l) (h : Avoid S p) :
    ∃ q : Route G x y (far G S x y), Avoid S q :=
  Nat.sSup_mem (s:=lengths G S x y) ⟨l,p,h⟩ ⟨(Fintype.card V),fun _ w => (fits w).le⟩

theorem far_limit (p : Route G x y l) (h : Avoid S p) :
    far G S x y + S.card < (Fintype.card V) := by
  classical
  obtain ⟨q,e⟩ := far_max p h
  have := capacity q Sᶜ (fun i hi => Finset.mem_compl.mpr (e i hi))
  rw [Finset.card_compl] at this
  omega

def Route.rest (p : Route G x y l) (k : ℕ) (hk : k ≤ l) : Route G (p.v k) y (l-k) where
  v i := p.v (k+i)
  start := by simp
  stop := by rw [Nat.add_sub_of_le hk,p.stop]
  edge i hi := p.edge (k+i) (by omega)
  inj i j hi hj e := by
    have := p.inj (k+i) (k+j) (by omega) (by omega) e
    omega

end Detour

open SimpleGraph
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r l : ℕ}
theorem Segment.trace (s : Segment c S r) {x y : V} (p : Route G x y l)
    (out : y ∉ S) (i : ℤ) (hi : 1 ≤ i) (ir : i ≤ r)
    (eq : p.v 0 = c.v i) (step : p.v 1 = c.v (i-1)) :
    i ≤ l ∧ ∀ j : ℕ, j ≤ i → p.v j = c.v (i-j) := by
  have z : ∀ j : ℕ, j ≤ i → j ≤ l ∧ p.v j = c.v (i-j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases a : j=0
      · subst j; simpa using eq
      have b := ih (j-1) (by omega) (by omega)
      have jl : j ≤ l := by
        by_contra! bad
        have e := b.2
        rw [show j-1=l by omega,p.stop] at e
        exact out (e.symm ▸ s.inside _ (by omega) (by omega))
      refine ⟨jl,?_⟩
      by_cases j1 : j=1
      · subst j; simpa using step
      have e := p.edge (j-1) (by omega)
      rw [b.2,show j-1+1=j by omega] at e
      rcases s.rigid _ (by omega) (by omega) e with k|k
      · rw [k]; congr 1; omega
      have d := ih (j-2) (by omega) (by omega)
      have := p.inj j (j-2) jl d.1 (by rw [k,d.2]; congr 1; omega)
      omega
  have := z i.toNat (by omega)
  exact ⟨by omega,fun j hj => (z j hj).2⟩
end Detour

open SimpleGraph
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r l : ℕ}
theorem Segment.index (s : Segment c S r) {v : V} (hv : v ∈ S) :
    ∃ i : ℤ, 1 ≤ i ∧ i ≤ r ∧ c.v i = v := by
  obtain ⟨i,l,u,e⟩ := window c 1 v
  exact ⟨i,l,by by_contra! bad; exact s.outside i bad (by omega) (e.symm ▸ hv),e⟩

theorem Segment.avoid (s : Segment c S r) {w : V} (o : w ∉ S)
    (p : Route G (c.v 0) w l) (miss : ∀ k ≤ l, p.v k ≠ c.v 1) : Avoid S p := by
  classical
  let U := (Finset.range (l+1)).filter (fun i => p.v i ∈ S)
  have cut (i j : ℕ) (hi : i ≤ l) (_hj : j ≤ l) (a : p.v i ∈ S) (b : p.v j ∉ S)
      (e : G.Adj (p.v i) (p.v j)) : p.v j = c.v (r+1) := by
    obtain ⟨u,lu,ru,eq⟩ := s.index a
    rw [← eq] at e
    rcases s.rigid _ lu ru e with d|d
    · have ne : u ≠ 1 := by
        intro h
        subst u
        exact miss i hi eq.symm
      exact (b (d.symm ▸ s.inside _ (by omega) (by omega))).elim
    · by_cases z : u=r
      · rw [d,z]
      exact (b (d.symm ▸ s.inside _ (by omega) (by omega))).elim
  intro i hi h
  have hu : U.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩⟩
  let a := U.min' hu
  let b := U.max' hu
  have ha := Finset.mem_filter.mp (show a ∈ U from U.min'_mem hu)
  have hb := Finset.mem_filter.mp (show b ∈ U from U.max'_mem hu)
  have al := Finset.mem_range.mp ha.1
  have bl := Finset.mem_range.mp hb.1
  have ab : a ≤ b := U.min'_le _ (U.max'_mem hu)
  have ap : a ≠ 0 := fun e => s.zero (by simpa [e,p.start] using ha.2)
  have bp : b ≠ l := fun e => o (by simpa [e,p.stop] using hb.2)
  have A := cut a (a-1) (by omega) (by omega) ha.2 (fun H => by
    have : a ≤ a-1 := U.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),H⟩)
    omega) (by simpa [show a-1+1=a by omega] using (p.edge (a-1) (by omega)).symm)
  have B := cut b (b+1) (by omega) (by omega) hb.2 (fun H => by
    have : b+1 ≤ b := U.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),H⟩)
    omega) (p.edge b (by omega))
  have := p.inj (a-1) (b+1) (by omega) (by omega) (A.trans B.symm)
  omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r l : ℕ}
theorem Segment.upperL (s : Segment c S r) {x w : V} (o : w ∉ S)
    (p : Route G x w l) (i : ℤ) (hi : 1 ≤ i) (ir : i ≤ r)
    (eq : p.v 0 = c.v i) (step : p.v 1 = c.v (i-1)) :
    l ≤ far G S w (c.v 0) + i.toNat := by
  obtain ⟨le,t⟩ := s.trace p o i hi ir eq step
  have a := t i.toNat (by omega)
  rw [show i-(i.toNat:ℤ)=0 by omega] at a
  let q : Route G (c.v 0) w (l-i.toNat) :=
    ⟨fun k => p.v (i.toNat+k),by simpa using a,by rw [Nat.add_sub_of_le (by omega),p.stop],
     fun k hk => p.edge _ (by omega),fun k j hk hj e => by
       have := p.inj (i.toNat+k) (i.toNat+j) (by omega) (by omega) e
       omega⟩
  have miss (k : ℕ) (hk : k ≤ l-i.toNat) : q.v k ≠ c.v 1 := by
    intro e
    have b := t (i.toNat-1) (by omega)
    rw [show i-↑(i.toNat-1:ℕ)=1 by omega] at b
    have := p.inj (i.toNat+k) (i.toNat-1) (by omega) (by omega) (e.trans b.symm)
    omega
  have h := s.avoid o q miss
  have := far_lower q.rev (S:=S) (fun k _ => h _ (Nat.sub_le _ _))
  omega

theorem Segment.above (s : Segment c S r) {w : V} (o : w ∉ S)
    (i : ℤ) (hi : 1 ≤ i) (ir : i ≤ r) (p : Route G w (c.v i) l) :
    l ≤ max (far G S w (c.v 0) + i.toNat)
      (far G S w (c.v (r+1)) + ((r:ℤ)+1-i).toNat) := by
  have z := p.rev.start
  have pos : 0 < l := by
    by_contra! bad
    have e : c.v i = w := z.symm.trans ((congrArg p.rev.v (show 0=l by omega)).trans p.rev.stop)
    exact o (e ▸ s.inside i hi ir)
  have e := p.rev.edge 0 pos
  rw [z] at e
  rcases s.rigid _ hi ir e with a|a
  · exact le_max_of_le_left (s.upperL o p.rev i hi ir z a)
  · apply le_max_of_le_right
    have t := s.mirror.upperL o p.rev ((r:ℤ)+1-i) (by omega) (by omega)
      (by simpa [Circle.flip] using z)
      (by simp only [Circle.flip,show (r:ℤ)+1-((r:ℤ)+1-i-1)=i+1 by omega]; exact a)
    simpa [Circle.flip] using t
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}
theorem Segment.card (s : Segment c S r) : r ≤ S.card := by
  let f : Fin r → ↥S := fun i => ⟨c.v (i.val+1),s.inside _ (by omega) (by omega)⟩
  have hf : Function.Injective f := by
    intro i j eq
    have := s.fit
    have e := c.inj ((i.val:ℤ)+1) ((j.val:ℤ)+1) (by omega) (by omega) (congrArg Subtype.val eq)
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f hf

theorem Segment.access (s : Segment c S r) (j : ℕ) (hj : j < (Fintype.card V)-r) :
    j ∈ lengths G S (c.v (-(j:ℤ))) (c.v 0) := by
  let p := c.arc (-(j:ℤ)) 0 (by omega) (by omega)
  have a : Avoid S p := by
    intro k hk
    change c.v (-(j:ℤ)+k) ∉ S
    rw [← c.period (-(j:ℤ)+k)]
    exact s.outside _ (by omega) (by omega)
  have h : ((0:ℤ)-(-↑j)).toNat ∈ lengths G S (c.v (-(j:ℤ))) (c.v 0) := ⟨p,a⟩
  simpa using h

theorem Segment.far_bounds (s : Segment c S r) (j : ℕ) (hj : j < (Fintype.card V)-r) :
    j ≤ far G S (c.v (-(j:ℤ))) (c.v 0) ∧ far G S (c.v (-(j:ℤ))) (c.v 0) < (Fintype.card V)-r := by
  obtain ⟨p,h⟩ := s.access j hj
  have := far_limit p h
  have := s.card
  exact ⟨far_lower p h,by omega⟩

theorem Segment.attach (s : Segment c S r) (j : ℕ) (hj : j < (Fintype.card V)-r)
    (i : ℤ) (hi : 1 ≤ i) (ir : i ≤ r) :
    far G S (c.v (-(j:ℤ))) (c.v 0) + i.toNat ∈
      pathLengths G (c.v (-(j:ℤ))) (c.v i) := by
  obtain ⟨p,h⟩ := s.access j hj
  obtain ⟨q,e⟩ := far_max p h
  have := s.fit
  let u := c.arc 1 i hi (by omega)
  have a : G.Adj (c.v 0) (c.v 1) := by simpa using c.edge 0
  have d : ∀ k t, k ≤ far G S (c.v (-(j:ℤ))) (c.v 0) → t ≤ (i-1).toNat →
      q.v k ≠ u.v t := by
    intro k t hk ht eq
    exact e k hk (eq.symm ▸ s.inside (1+t) (by omega) (by omega))
  have v := toWalk (q.join u a d)
  rw [Nat.add_assoc,show 1+(i-1).toNat=i.toNat by omega] at v
  exact v
end Detour

namespace Detour
theorem branch (r a b : ℕ) :
    Set.InjOn (fun i : ℕ => max (a+i) (b+r+1-i)) (Set.Icc 1 r) ↔
    a+r ≤ b+1 ∨ b+r ≤ a+1 := by
  constructor
  · intro h
    by_contra! e
    let i := max 1 (b+1-a)
    let j := b+r+1-a-i
    have ii : i ∈ Set.Icc 1 r := by simp only [Set.mem_Icc]; unfold i; omega
    have jj : j ∈ Set.Icc 1 r := by simp only [Set.mem_Icc]; unfold j i; omega
    have := h ii jj (by dsimp only; unfold j i; omega)
    unfold j i at this
    omega
  · intro h i hi j hj he
    simp only [Set.mem_Icc] at hi hj he
    omega

theorem near_boundary {r m : ℕ} (hr : 3 ≤ r) (hm : r ≤ m)
    (a b : ℕ → ℕ)
    (limits : ∀ i < m, i ≤ a i ∧ a i < m ∧ m ≤ b i + i + 1 ∧ b i < m)
    (inj : ∀ i < m, Set.InjOn (fun j : ℕ => max (a i+j) (b i+r+1-j)) (Set.Icc 1 r)) :
    2*r ≤ m+2 := by
  have h := limits (r-2) (by omega)
  have k := (branch r _ _).mp (inj (r-2) (by omega))
  omega
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}
theorem Segment.reflect (_s : Segment c S r) (j : ℕ) (hj : j < (Fintype.card V)-r) :
    (c.flip (r+1)).v (-↑((Fintype.card V)-r-1-j:ℕ)) = c.v (-(j:ℤ)) := by
  simp only [Circle.flip]
  rw [show (r:ℤ)+1-(-↑((Fintype.card V)-r-1-j:ℕ))=-(j:ℤ)+(Fintype.card V) by omega,c.period]

theorem Segment.formula (s : Segment c S r) (j : ℕ) (hj : j < (Fintype.card V)-r)
    (i : ℕ) (hi : 1 ≤ i) (ir : i ≤ r) :
    detourDistance G (c.v (-(j:ℤ))) (c.v i) =
      max (far G S (c.v (-(j:ℤ))) (c.v 0)+i) (far G S (c.v (-(j:ℤ))) (c.v (r+1))+r+1-i) := by
  have o : c.v (-(j:ℤ)) ∉ S := by
    rw [← c.period (-(j:ℤ))]
    exact s.outside _ (by omega) (by omega)
  have ne : c.v (-(j:ℤ)) ≠ c.v i := fun e =>
    o (e.symm ▸ s.inside i (by omega) (by omega))
  have a := s.attach j hj i (by omega) (by omega)
  have b := s.mirror.attach ((Fintype.card V)-r-1-j) (by omega) ((r:ℤ)+1-i) (by omega) (by omega)
  rw [s.reflect j hj] at b
  simp only [Circle.flip,sub_zero,sub_sub_cancel] at b
  obtain ⟨p,u,pu⟩ := a
  obtain ⟨q,v,qv⟩ := b
  obtain ⟨z⟩ := attained (ofWalk p u) ne
  have l := lower (ofWalk p u) ne
  have k := lower (ofWalk q v) ne
  have m := s.above o i (by omega) (by omega) z
  omega

theorem Segment.fork (s : Segment c S r) (j : ℕ) (hj : j < (Fintype.card V)-r) :
    let a := far G S (c.v (-(j:ℤ))) (c.v 0)
    let b := far G S (c.v (-(j:ℤ))) (c.v (r+1))
    (a+r ≤ b+1 ∨ b+r ≤ a+1) ∧ j ≤ a ∧ a < (Fintype.card V)-r ∧ (Fintype.card V)-r-1-j ≤ b ∧ b < (Fintype.card V)-r := by
  have o : c.v (-(j:ℤ)) ∉ S := by
    rw [← c.period (-(j:ℤ))]
    exact s.outside _ (by omega) (by omega)
  have t := s.mirror.far_bounds ((Fintype.card V)-r-1-j) (by omega)
  rw [s.reflect j hj] at t
  simp only [Circle.flip,sub_zero] at t
  obtain ⟨l,u⟩ := s.far_bounds j hj
  refine ⟨(branch _ _ _).mp ?_,l,u,t⟩
  intro i hi k hk eq
  simp only [Set.mem_Icc] at hi hk
  have e := s.ddd.2.2 _ o _ (s.inside i (by omega) (by omega)) _ (s.inside k (by omega) (by omega))
  rw [s.formula j hj i hi.1 hi.2,s.formula j hj k hk.1 hk.2] at e
  by_contra ne
  apply e _ eq
  intro he
  have := s.fit
  have := c.inj _ _ (by omega) (by omega) he
  omega
end Detour

open SimpleGraph
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}
theorem Segment.cross (s : Segment c S r) (i j : ℕ)
    (hij : i+1 < j) (hj : j < (Fintype.card V)-r) (adj : G.Adj (c.v (-(i:ℤ))) (c.v (-(j:ℤ)))) :
    j ≤ far G S (c.v (-↑(i+1:ℕ))) (c.v 0) := by
  let q := (c.arc (-(j:ℤ)) (-↑(i+1:ℕ)) (by omega) (by omega)).rev
  let u := c.arc (-(i:ℤ)) 0 (by omega) (by omega)
  have dis : ∀ a b, a ≤ (-↑(i+1:ℕ)-(-(j:ℤ))).toNat → b ≤ ((0:ℤ)-(-↑i)).toNat →
      q.v a ≠ u.v b := by
    intro a b ha hb e
    change c.v (-(j:ℤ)+↑((-↑(i+1:ℕ)-(-(j:ℤ))).toNat-a)) = c.v (-(i:ℤ)+b) at e
    have := c.inj _ _ (by omega) (by omega) e
    omega
  have h : Avoid S (q.join u adj.symm dis) := by
    intro k hk
    simp only [Route.join,Route.rev,Circle.arc,q,u]
    split
    · rw [← c.period]
      exact s.outside _ (by omega) (by omega)
    · rw [← c.period]
      exact s.outside _ (by omega) (by omega)
  have := far_lower _ h
  omega
end Detour

open SimpleGraph
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}
theorem Segment.cut (s : Segment c S r) (x : ℕ) (hx : x+1 < (Fintype.card V)-r)
    (cross : ∀ i j : ℕ, i < x → x < j → j < (Fintype.card V)-r →
      ¬ G.Adj (c.v (-(i:ℤ))) (c.v (-(j:ℤ)))) :
    far G S (c.v (-(x:ℤ))) (c.v (r+1)) ≤ (Fintype.card V)-r-1-x := by
  have fit := s.fit
  have h := s.mirror.access ((Fintype.card V)-r-1-x) (by omega)
  rw [s.reflect x (by omega)] at h
  simp only [Circle.flip,sub_zero] at h
  obtain ⟨w,u⟩ := h
  obtain ⟨q,e⟩ := far_max w u
  let l := far G S (c.v (-(x:ℤ))) (c.v (r+1))
  let p := q.rev
  have all (t : ℕ) (ht : t < l) :
      ∃ j : ℕ, x < j ∧ j < (Fintype.card V)-r ∧ p.v t = c.v (-(j:ℤ)) := by
    induction t with
    | zero =>
      refine ⟨(Fintype.card V)-r-1,by omega,by omega,?_⟩
      rw [p.start,← c.period (-↑((Fintype.card V)-r-1:ℕ)),show -↑((Fintype.card V)-r-1:ℕ)+((Fintype.card V):ℤ)=r+1 by omega]
    | succ t ih =>
      obtain ⟨j,xj,jm,ej⟩ := ih (by omega)
      obtain ⟨k,kl,ku,ek⟩ := window c 1 (p.v (t+1))
      have out : p.v (t+1) ∉ S := e _ (Nat.sub_le _ _)
      have kr : r < k := by
        by_contra! bad
        exact out (ek ▸ s.inside k kl bad)
      let i := (((Fintype.card V):ℤ)-k).toNat
      have ei : p.v (t+1) = c.v (-(i:ℤ)) := by
        rw [← c.period (-(i:ℤ)),show -(i:ℤ)+(Fintype.card V)=k by unfold i; omega,ek]
      have im : i < (Fintype.card V)-r := by unfold i; omega
      refine ⟨i,?_,im,ei⟩
      rcases lt_trichotomy i x with a|a|a
      · have ad := (p.edge t (by change t < l; omega)).symm
        rw [ei,ej] at ad
        exact (cross i j a xj jm ad).elim
      · rw [a] at ei
        have ne := p.inj (t+1) l ht.le le_rfl (ei.trans p.stop.symm)
        omega
      · exact a
  choose f hf using fun t : Fin l => all t.val t.isLt
  let g : Fin l → Fin ((Fintype.card V)-r-1-x) := fun t =>
    ⟨f t-x-1,by have := hf t; omega⟩
  have inj : Function.Injective g := by
    intro i j eq
    have hi := hf i
    have hj := hf j
    have val := congrArg Fin.val eq
    simp only [g] at val
    have fe : f i = f j := by omega
    exact Fin.ext (p.inj i j i.isLt.le j.isLt.le (by rw [hi.2.2,hj.2.2,fe]))
  simpa [l] using Fintype.card_le_of_injective g inj
end Detour

open SimpleGraph AlsinaiAhmed41
namespace Detour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
variable {c : Circle G (Fintype.card V)} {r : ℕ}
theorem Segment.close (s : Segment c S r) (x : ℕ) (hx : x+1 < (Fintype.card V)-r)
    (large : (Fintype.card V)-r ≤ 2*x+2) (small : x < r)
    (left : far G S (c.v (-(x:ℤ))) (c.v 0)+r ≤ far G S (c.v (-(x:ℤ))) (c.v (r+1))+1) :
    False := by
  have hr := s.lo
  have hn := s.hi
  have cut := s.cut x hx (by
    intro i j ix xj jm adj
    have a := s.cross i j (by omega) jm adj
    have t := s.fork (i+1) (by omega)
    by_cases eq : i+1 = x
    · rw [eq] at a t
      omega
    · omega)
  have := s.fork x (by omega)
  omega

theorem Segment.impossible (s : Segment c S r) : False := by
  have hr := s.lo
  have hn := s.hi
  have fit := s.fit
  have t := s.fork (r-2) (by omega)
  by_cases small : (Fintype.card V)-r ≤ 2*r-2
  · exact s.close (r-2) (by omega) (by omega) (by omega) (by omega)
  have m := s.fork (r-1) (by omega)
  rcases m.1 with l|l
  · exact s.close (r-1) (by omega) (by omega) (by omega) l
  · apply s.mirror.close ((Fintype.card V)-r-1-(r-1)) (by omega) (by omega) (by omega)
    rw [s.reflect (r-1) (by omega)]
    simpa [Circle.flip] using l

theorem upper [DecidableEq V] (g : G.IsHamiltonian) (hn : 5 ≤ (Fintype.card V)) (h : IsDDD G S) :
    S.card ≤ max 2 ((Fintype.card V)/3) := by
  classical
  obtain ⟨c⟩ := circle g hn
  by_contra! bad
  obtain ⟨t,r,s⟩ := onlyBlock c h (by omega) (by omega)
  exact s.impossible
end Detour
