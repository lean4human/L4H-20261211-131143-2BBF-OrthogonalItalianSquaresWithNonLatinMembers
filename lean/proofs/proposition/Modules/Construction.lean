import Mathlib

namespace Italian
def seed (n : ℕ) := 5 ≤ n ∧ n ≤ 19 ∨ n=22 ∨ n=26 ∨ n=27 ∨ n=30 ∨ n=46 ∨ n=66
def valid (k : ℕ) := 5 ≤ k ∧ (k%6=1 ∨ k%6=5 ∨ k=8 ∨ k=9 ∨ k=16)
def fits (n k : ℕ) := valid k ∧ 4*k ≤ n ∧ n ≤ 5*k ∧ n ≠ 4*k+2
theorem small (n : ℕ) (a : 5 ≤ n) (b : n < 100) :
    seed n ∨ ∃ k, fits n k := by
  by_cases s : seed n
  · exact .inl s
  right
  unfold seed at s
  by_contra! e
  have h (k : ℕ) (w : valid k) : n < 4*k ∨ 5*k<n ∨ n=4*k+2 := by
    by_contra! z
    exact e k ⟨w,z.1,z.2.1,z.2.2⟩
  have u1 := h 5 (by unfold valid; decide)
  have u2 := h 7 (by unfold valid; decide)
  have u3 := h 8 (by unfold valid; decide)
  have u4 := h 9 (by unfold valid; decide)
  have u5 := h 11 (by unfold valid; decide)
  have u6 := h 13 (by unfold valid; decide)
  have u7 := h 16 (by unfold valid; decide)
  have u8 := h 17 (by unfold valid; decide)
  have u9 := h 19 (by unfold valid; decide)
  have u10 := h 23 (by unfold valid; decide)
  omega

theorem large (n : ℕ) (b : 100 ≤ n) : ∃ k, fits n k := by
  let d := (n-3)/4
  have r : ∃ k, k ≤ d ∧ d ≤ k+3 ∧ (k%6=1 ∨ k%6=5) := by
    by_cases g : d%6=0
    · exact ⟨d-1,by omega,by omega,Or.inr (by omega)⟩
    by_cases f : d%6=5
    · exact ⟨d,by omega,by omega,Or.inr f⟩
    exact ⟨6*(d/6)+1,by omega,by omega,Or.inl (by omega)⟩
  obtain ⟨k,a,c,e⟩ := r
  refine ⟨k,⟨by omega,?_⟩,by omega,by omega,by omega⟩
  tauto

theorem induction (P : ℕ → Prop) (base : ∀ n, seed n → P n)
    (step : ∀ k t, valid k → t ≤ k → t ≠ 2 → P k → (5 ≤ t → P t) → P (4*k+t))
    (n : ℕ) (hn : 5 ≤ n) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have z : seed n ∨ ∃ k, fits n k := by
      by_cases h : n < 100
      · exact small n hn h
      exact .inr (large n (by omega))
    rcases z with s|⟨k,hk,a,b,c⟩
    · exact base n s
    have p := hk.1
    have e := step k (n-4*k) hk (by omega) (by omega)
      (ih k (by omega) p) (ih (n-4*k) (by omega))
    rwa [Nat.add_sub_of_le a] at e
end Italian

namespace Italian
variable {X Y : Type} [LinearOrder X] [Fintype X] [LinearOrder Y] [Fintype Y]
def Line (f : X → ℤ) : Prop :=
    ∑ x, f x = 1 ∧ ∀ a b, a < b → f a ≠ 0 → f b ≠ 0 →
      (∀ c, a < c → c < b → f c = 0) → f a ≠ f b

omit [LinearOrder X] [LinearOrder Y] in
theorem reindex_sum (e : X ↪ Y) (g : Y → ℤ)
    (z : ∀ y, g y ≠ 0 → ∃ x, e x = y) :
    ∑ y, g y = ∑ x, g (e x) := by
  rw [← Finset.sum_map]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro y _ hy
  by_contra h
  obtain ⟨x,rfl⟩ := z y h
  exact hy (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩)

theorem Line.extend {f : X → ℤ} (h : Line f) (e : X ↪o Y) {g : Y → ℤ}
    (agree : ∀ x, g (e x) = f x)
    (off : ∀ y, g y ≠ 0 → ∃ x, e x = y) : Line g := by
  constructor
  · rw [reindex_sum e.toEmbedding g off]
    change ∑ x, g (e x) = 1
    simp only [agree]
    exact h.1
  intro a b ab ha hb t
  obtain ⟨i,rfl⟩ := off a ha
  obtain ⟨j,rfl⟩ := off b hb
  rw [agree] at ha hb
  rw [agree,agree]
  apply h.2 i j (e.lt_iff_lt.mp ab) ha hb
  intro k ik kj
  rw [← agree]
  exact t _ (e.lt_iff_lt.mpr ik) (e.lt_iff_lt.mpr kj)

theorem Line.single {g : X → ℤ} (a : X) (p : g a = 1)
    (z : ∀ b, g b ≠ 0 → b = a) : Line g := by
  constructor
  · rw [Finset.sum_eq_single a]
    · exact p
    · exact fun b _ ne => Classical.byContradiction (fun h => ne (z b h))
    · simp
  intro i j lt hi hj
  exact False.elim ((ne_of_lt lt) ((z i hi).trans (z j hj).symm))
end Italian

namespace Italian
variable {X : Type} [LinearOrder X] [Fintype X]
abbrev Cube (X : Type) := X → X → X → ℤ
def Square (A : Cube X) : Prop :=
  (∀ i j k, A i j k = -1 ∨ A i j k = 0 ∨ A i j k = 1) ∧
  (∀ i k, Line (fun j => A i j k)) ∧
  (∀ j k, Line (fun i => A i j k)) ∧
  (∀ i j, Line (fun k => A i j k))
def Orth (A B : Cube X) : Prop :=
  ∀ k l, ∑ i, ∑ j, A i j k * B i j l = 1
def Has (X : Type) [LinearOrder X] [Fintype X] : Prop :=
  ∃ A B : Cube X, Square A ∧ Square B ∧ Orth A B ∧
    (∃ i j k, A i j k = -1 ∨ B i j k = -1)

variable {Y : Type} [LinearOrder Y] [Fintype Y]
omit [LinearOrder X] [LinearOrder Y] in
theorem lift_pair_sum (e : X ↪ Y) (g : Y → Y → ℤ)
    (off : ∀ i j, g i j ≠ 0 → (∃ x, e x = i) ∧ (∃ y, e y = j)) :
    ∑ i, ∑ j, g i j = ∑ i, ∑ j, g (e i) (e j) := by
  have h : ∀ i, (∑ j, g i j) ≠ 0 → ∃ x, e x = i := by
    intro i ne
    by_contra u
    exact ne (Finset.sum_eq_zero (fun j _ => Classical.byContradiction
      (fun v => u (off i j v).1)))
  rw [reindex_sum e _ h]
  exact Finset.sum_congr rfl fun i _ => reindex_sum e _ fun j hj => (off _ j hj).2

variable {I : Type} {D : I → Type} [∀ b, LinearOrder (D b)] [∀ b, Fintype (D b)]
structure Cover (X : Type) [LinearOrder X] (D : I → Type) [∀ b, LinearOrder (D b)] where
  incl : ∀ b, D b ↪o X
  active : ∀ b, D b → D b → Prop
  symm : ∀ b i j, active b i j → active b j i
  covers : ∀ x y, ∃ b i j, active b i j ∧ incl b i = x ∧ incl b j = y
  unique : ∀ b c i j u v, active b i j → active c u v →
    incl b i = incl c u → incl b j = incl c v → b = c

structure Local (p : X → X → Prop) (A : Cube X) : Prop where
  val : ∀ i j k, A i j k = -1 ∨ A i j k = 0 ∨ A i j k = 1
  support : ∀ i j k, A i j k ≠ 0 → p i j ∧ p i k ∧ p j k
  row : ∀ i k, p i k → Line (fun j => A i j k)
  col : ∀ j k, p j k → Line (fun i => A i j k)
  cell : ∀ i j, p i j → Line (fun k => A i j k)
end Italian

namespace Italian.Cover
variable {X I : Type} [LinearOrder X] {D : I → Type} [∀ b, LinearOrder (D b)]
variable (C : Cover X D) (A : ∀ b, Cube (D b))
noncomputable def glue (x y z : X) : ℤ := by
  classical
  exact if h : ∃ b i j k, C.active b i j ∧ C.incl b i = x ∧
    C.incl b j = y ∧ C.incl b k = z then
      A h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
        h.choose_spec.choose_spec.choose_spec.choose else 0

theorem agree (b : I) (i j k : D b) (p : C.active b i j) :
    C.glue A (C.incl b i) (C.incl b j) (C.incl b k) = A b i j k := by
  unfold glue
  split
  next h =>
    have s := h.choose_spec.choose_spec.choose_spec.choose_spec
    have r := C.unique _ b _ _ i j s.1 p s.2.1 s.2.2.1
    exact (show ∀ (c : I) (u v w : D c), c = b →
      C.incl c u = C.incl b i → C.incl c v = C.incl b j →
      C.incl c w = C.incl b k → A c u v w = A b i j k from by
        intro c u v w e
        subst c
        intro a d f
        rw [(C.incl b).injective a,(C.incl b).injective d,(C.incl b).injective f])
      _ _ _ _ r s.2.1 s.2.2.1 s.2.2.2
  next h => exact False.elim (h ⟨b,i,j,k,p,rfl,rfl,rfl⟩)

theorem witness (x y z : X) (e : C.glue A x y z ≠ 0) :
    ∃ b i j k, C.active b i j ∧ C.incl b i = x ∧ C.incl b j = y ∧ C.incl b k = z ∧
      A b i j k ≠ 0 := by
  have t : ∃ b i j k, C.active b i j ∧ C.incl b i = x ∧ C.incl b j = y ∧ C.incl b k = z := by
    by_contra u
    exact e (by unfold glue; rw [dite_eq_right u])
  obtain ⟨b,i,j,k,p,rfl,rfl,rfl⟩ := t
  exact ⟨b,i,j,k,p,rfl,rfl,rfl,by rwa [C.agree A b i j k p] at e⟩

theorem outside {b : I} {i j : D b} {z : X} (p : C.active b i j)
    (q : C.glue A (C.incl b i) (C.incl b j) z ≠ 0) :
    ∃ k, C.incl b k = z := by
  obtain ⟨c,u,v,w,h,a,d,f,_⟩ := C.witness A _ _ _ q
  have eq := C.unique c b u v i j h p a d
  subst c
  exact ⟨w,f⟩
end Italian.Cover

namespace Italian.Cover
variable {X I : Type} [LinearOrder X] {D : I → Type} [∀ b, LinearOrder (D b)]
variable [∀ b, Fintype (D b)] (C : Cover X D) (A : ∀ b, Cube (D b))
variable (h : ∀ b, Local (C.active b) (A b))
include h
theorem row_mem {b : I} {i k : D b} {y : X} (p : C.active b i k)
    (q : C.glue A (C.incl b i) y (C.incl b k) ≠ 0) :
    ∃ j, C.incl b j = y ∧ C.active b i j := by
  obtain ⟨c,u,v,w,g,a,d,f,t⟩ := C.witness A _ _ _ q
  have eq := C.unique c b u w i k ((h c).support _ _ _ t).2.1 p a f
  subst c
  exact ⟨v,d,by rwa [← (C.incl b).injective a]⟩

theorem col_mem {b : I} {j k : D b} {x : X} (p : C.active b j k)
    (q : C.glue A x (C.incl b j) (C.incl b k) ≠ 0) :
    ∃ i, C.incl b i = x ∧ C.active b i j := by
  obtain ⟨c,u,v,w,g,a,d,f,t⟩ := C.witness A _ _ _ q
  have eq := C.unique c b v w j k ((h c).support _ _ _ t).2.2 p d f
  subst c
  exact ⟨u,a,by rwa [← (C.incl b).injective d]⟩

theorem agree' (b : I) (i j k : D b) (p : C.active b i k ∨ C.active b j k) :
    C.glue A (C.incl b i) (C.incl b j) (C.incl b k) = A b i j k := by
  by_cases e : C.active b i j
  · exact C.agree A b i j k e
  have z : A b i j k = 0 := by
    by_contra t
    exact e ((h b).support _ _ _ t).1
  rw [z]
  by_contra t
  rcases p with p|p
  · obtain ⟨l,a,r⟩ := C.row_mem A h p t
    exact e (by rwa [← (C.incl b).injective a])
  · obtain ⟨l,a,r⟩ := C.col_mem A h p t
    exact e (by rwa [← (C.incl b).injective a])

theorem square [Fintype X] : Square (C.glue A) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y z
    by_cases u : C.glue A x y z = 0
    · exact .inr (.inl u)
    obtain ⟨b,i,j,k,p,rfl,rfl,rfl,_⟩ := C.witness A _ _ _ u
    rw [C.agree A b i j k p]
    exact (h b).val _ _ _
  · intro x z
    obtain ⟨b,i,k,p,rfl,rfl⟩ := C.covers x z
    apply ((h b).row i k p).extend (C.incl b)
    · exact fun j => C.agree' A h b i j k (.inl p)
    intro y q
    obtain ⟨j,e,_⟩ := C.row_mem A h p q
    exact ⟨j,e⟩
  · intro y z
    obtain ⟨b,j,k,p,rfl,rfl⟩ := C.covers y z
    apply ((h b).col j k p).extend (C.incl b)
    · exact fun i => C.agree' A h b i j k (.inr p)
    intro x q
    obtain ⟨i,e,_⟩ := C.col_mem A h p q
    exact ⟨i,e⟩
  · intro x y
    obtain ⟨b,i,j,p,rfl,rfl⟩ := C.covers x y
    exact ((h b).cell i j p).extend (C.incl b) (fun k => C.agree A b i j k p)
      (fun _ t => C.outside A p t)
end Italian.Cover

namespace Italian
structure LocalPair {X : Type} [LinearOrder X] [Fintype X] (p : X → X → Prop)
    (A B : Cube X) : Prop where
  fst : Local p A
  snd : Local p B
  support : ∀ i j k l, A i j k * B i j l ≠ 0 → p k l
  orth : ∀ k l, p k l → ∑ i, ∑ j, A i j k * B i j l = 1
namespace Cover
variable {X I : Type} [LinearOrder X] {D : I → Type} [∀ b, LinearOrder (D b)]
variable [∀ b, Fintype (D b)] (C : Cover X D) (A B : ∀ b, Cube (D b))
variable (h : ∀ b, LocalPair (C.active b) (A b) (B b))
include h
theorem pair_mem {b : I} {k l : D b} {x y : X} (p : C.active b k l)
    (q : C.glue A x y (C.incl b k) * C.glue B x y (C.incl b l) ≠ 0) :
    ∃ i j, C.incl b i = x ∧ C.incl b j = y ∧ C.active b i j := by
  obtain ⟨c,i,j,u,r,rfl,rfl,e,a⟩ := C.witness A _ _ _ (left_ne_zero_of_mul q)
  obtain ⟨v,f⟩ := C.outside B r (right_ne_zero_of_mul q)
  have s : C.active c u v := by
    apply (h c).support i j
    rw [← C.agree A c i j u r,← C.agree B c i j v r,e,f]
    exact q
  have eq := C.unique c b u v k l s p e f
  subst c
  exact ⟨i,j,rfl,rfl,r⟩

theorem orth [Fintype X] : Orth (C.glue A) (C.glue B) := by
  intro z w
  obtain ⟨b,k,l,p,rfl,rfl⟩ := C.covers z w
  let g := fun x y => C.glue A x y (C.incl b k) * C.glue B x y (C.incl b l)
  change (∑ x, ∑ y, g x y) = 1
  rw [lift_pair_sum (C.incl b).toEmbedding g (by
    intro x y q
    obtain ⟨i,j,a,d,_⟩ := C.pair_mem A B h p q
    exact ⟨⟨i,a⟩,⟨j,d⟩⟩),← (h b).orth k l p]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change g (C.incl b i) (C.incl b j) = _
  by_cases t : C.active b i j
  · unfold g
    rw [C.agree A b i j k t,C.agree B b i j l t]
  have u : A b i j k = 0 := by
    by_contra a
    exact t ((h b).fst.support _ _ _ a).1
  rw [u,zero_mul]
  by_contra a
  obtain ⟨i',j',e,f,r⟩ := C.pair_mem A B h p a
  exact t (by rwa [← (C.incl b).injective e,← (C.incl b).injective f])

theorem assemble [Fintype X]
    (neg : ∃ b i j k, A b i j k = -1 ∨ B b i j k = -1) : Has X := by
  refine ⟨C.glue A,C.glue B,C.square A (fun b => (h b).fst),
    C.square B (fun b => (h b).snd),C.orth A B h,?_⟩
  obtain ⟨b,i,j,k,s⟩ := neg
  refine ⟨C.incl b i,C.incl b j,C.incl b k,?_⟩
  rcases s with s|s
  · left
    rwa [C.agree A b i j k ((h b).fst.support i j k (by omega)).1]
  right
  rwa [C.agree B b i j k ((h b).snd.support i j k (by omega)).1]
end Cover
end Italian

namespace Italian
variable {X : Type} [LinearOrder X] [Fintype X]
def Table (f : X → X → X) : Prop :=
  (∀ i, f i i = i) ∧
  (∀ i k, ∃ j, f i j = k ∧ ∀ u, f i u = k → u=j) ∧
  (∀ j k, ∃ i, f i j = k ∧ ∀ u, f u j = k → u=i)
def Mate (f g : X → X → X) : Prop :=
  ∀ k l, ∃ i j, f i j = k ∧ g i j = l ∧
    ∀ u v, f u v = k → g u v = l → u=i ∧ v=j
def mask (f : X → X → X) : Cube X :=
  fun i j k => if i ≠ j ∧ f i j = k then 1 else 0
omit [Fintype X] in
theorem mask_ne {f : X → X → X} {i j k : X} :
    mask f i j k ≠ 0 ↔ i ≠ j ∧ f i j = k := by simp [mask]
theorem masked {f : X → X → X} (t : Table f) : Local (· ≠ ·) (mask f) := by
  constructor
  · intro i j k
    unfold mask
    split <;> simp
  · intro i j k u
    obtain ⟨e,rfl⟩ := mask_ne.mp u
    refine ⟨e,?_,?_⟩
    · intro a
      obtain ⟨_,_,v⟩ := t.2.1 i i
      exact e ((v i (t.1 i)).trans (v j a.symm).symm)
    intro a
    obtain ⟨_,_,v⟩ := t.2.2 j j
    exact e ((v i a.symm).trans (v j (t.1 j)).symm)
  · intro i k ne
    obtain ⟨j,a,v⟩ := t.2.1 i k
    have d : i ≠ j := by rintro rfl; exact ne ((t.1 i).symm.trans a)
    exact Line.single j (ite_eq_left ⟨d,a⟩) fun _ h => v _ (mask_ne.mp h).2
  · intro j k ne
    obtain ⟨i,a,v⟩ := t.2.2 j k
    have d : i ≠ j := by intro h; subst i; exact ne ((t.1 j).symm.trans a)
    exact Line.single i (ite_eq_left ⟨d,a⟩) fun _ h => v _ (mask_ne.mp h).2
  · intro i j ne
    exact Line.single (f i j) (ite_eq_left ⟨ne,rfl⟩) fun _ h => (mask_ne.mp h).2.symm
def f4 : Fin 4 → Fin 4 → Fin 4 := ![![0, 2, 3, 1],
  ![3, 1, 0, 2],
  ![1, 3, 2, 0],
  ![2, 0, 1, 3]]
def g4 : Fin 4 → Fin 4 → Fin 4 := ![![0, 3, 1, 2],
  ![2, 1, 3, 0],
  ![3, 0, 2, 1],
  ![1, 2, 0, 3]]
theorem data4 : Table f4 ∧ Table g4 ∧ Mate f4 g4 := by
  unfold Table Mate
  decide +kernel
def f5 : Fin 5 → Fin 5 → Fin 5 := ![![0, 2, 4, 1, 3],
  ![4, 1, 3, 0, 2],
  ![3, 0, 2, 4, 1],
  ![2, 4, 1, 3, 0],
  ![1, 3, 0, 2, 4]]
def g5 : Fin 5 → Fin 5 → Fin 5 := ![![0, 3, 1, 4, 2],
  ![3, 1, 4, 2, 0],
  ![1, 4, 2, 0, 3],
  ![4, 2, 0, 3, 1],
  ![2, 0, 3, 1, 4]]
theorem data5 : Table f5 ∧ Table g5 ∧ Mate f5 g5 := by
  unfold Table Mate
  decide +kernel
end Italian

namespace Italian
variable {X : Type} [LinearOrder X] [Fintype X]
theorem masked_pair {f g : X → X → X} (h : Table f ∧ Table g ∧ Mate f g) :
    LocalPair (· ≠ ·) (mask f) (mask g) := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨masked a,masked b,?_,?_⟩
  · intro i j k l ne e
    subst l
    obtain ⟨d,u⟩ := mask_ne.mp (left_ne_zero_of_mul ne)
    obtain ⟨_,v⟩ := mask_ne.mp (right_ne_zero_of_mul ne)
    obtain ⟨x,y,_,_,r⟩ := c k k
    obtain ⟨rfl,rfl⟩ := r i j u v
    obtain ⟨s,t⟩ := r k k (a.1 k) (b.1 k)
    exact d (s.symm.trans t)
  intro k l p
  obtain ⟨x,y,e,d,r⟩ := c k l
  have xy : x ≠ y := by
    rintro rfl
    exact p (e.symm.trans ((a.1 _).trans ((b.1 _).symm.trans d)))
  have only : ∀ u v, mask f u v k * mask g u v l ≠ 0 → u=x ∧ v=y :=
    fun u v q => r u v (mask_ne.mp (left_ne_zero_of_mul q)).2
      (mask_ne.mp (right_ne_zero_of_mul q)).2
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp [mask,xy,e,d]
    · intro v _ ev
      by_contra q
      exact ev (only _ _ q).2
    simp
  · intro u _ eu
    apply Finset.sum_eq_zero
    intro v _
    by_contra q
    exact eu (only _ _ q).1
  simp
end Italian

namespace Italian
variable {X I : Type} [LinearOrder X]
structure Plan (X I : Type) where
  pts : I → Finset X
  full : I → Prop
  part : ∀ x y, ∃! b, x ∈ pts b ∧ y ∈ pts b ∧ (full b ∨ x ≠ y)
namespace Plan
variable (P : Plan X I)
abbrev size (b : I) := (P.pts b).card
noncomputable def inc (b : I) : Fin (P.size b) ↪o X :=
  (P.pts b).orderEmbOfFin rfl
theorem mem (b : I) (i : Fin (P.size b)) : P.inc b i ∈ P.pts b :=
  Finset.orderEmbOfFin_mem _ _ _
theorem onto (b : I) {x : X} (h : x ∈ P.pts b) : ∃ i, P.inc b i = x := by
  change x ∈ Set.range ((P.pts b).orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact h
noncomputable def cover : Cover X (fun b => Fin (P.size b)) where
  incl := P.inc
  active b i j := P.full b ∨ i ≠ j
  symm _ _ _ h := h.imp_right Ne.symm
  covers x y := by
    obtain ⟨b,⟨a,d,f⟩,_⟩ := P.part x y
    obtain ⟨i,rfl⟩ := P.onto b a
    obtain ⟨j,rfl⟩ := P.onto b d
    exact ⟨b,i,j,f.imp_right (fun e t => e (congrArg (P.inc b) t)),rfl,rfl⟩
  unique b c i j u v s t e f := by
    apply (P.part (P.inc b i) (P.inc b j)).unique
    · exact ⟨P.mem b i,P.mem b j,s.imp_right (P.inc b).injective.ne⟩
    rw [e,f]
    exact ⟨P.mem c u,P.mem c v,t.imp_right (P.inc c).injective.ne⟩
end Plan
end Italian

namespace Italian
def Enough (n : ℕ) : Prop :=
  ∃ A B : Cube (Fin n), Square A ∧ Square B ∧ Orth A B ∧
    (5 ≤ n → ∃ i j k, A i j k = -1 ∨ B i j k = -1)
theorem enough_of_has {n : ℕ} (h : Has (Fin n)) : Enough n := by
  obtain ⟨A,B,a,b,c,d⟩ := h
  exact ⟨A,B,a,b,c,fun _ => d⟩
theorem piece {n : ℕ} (p : Prop) (h : p → Enough n) (s : ¬p → n=4 ∨ n=5) :
    ∃ A B : Cube (Fin n), LocalPair (fun i j => p ∨ i≠j) A B ∧
      (p → 5 ≤ n → ∃ i j k, A i j k = -1 ∨ B i j k = -1) := by
  by_cases a : p
  · obtain ⟨A,B,⟨x,y,z,w⟩,⟨r,t,u,v⟩,o,d⟩ := h a
    refine ⟨A,B,⟨⟨x,?_,fun i k _ => y i k,fun j k _ => z j k,fun i j _ => w i j⟩,
      ⟨r,?_,fun i k _ => t i k,fun j k _ => u j k,fun i j _ => v i j⟩,
      fun _ _ _ _ _ => .inl a,fun k l _ => o k l⟩,fun _ => d⟩ <;>
      exact fun _ _ _ _ => ⟨.inl a,.inl a,.inl a⟩
  simp only [a,false_or,false_implies, and_true]
  rcases s a with rfl|rfl
  · exact ⟨_,_,masked_pair data4⟩
  · exact ⟨_,_,masked_pair data5⟩

theorem Plan.finish {X I : Type} [LinearOrder X] [Fintype X] (P : Plan X I)
    (h : ∀ b, P.full b → Enough (P.size b))
    (s : ∀ b, ¬ P.full b → P.size b=4 ∨ P.size b=5)
    (d : ∃ b, P.full b ∧ 5 ≤ P.size b) : Has X := by
  choose A B loc neg using fun b => piece (P.full b) (h b) (s b)
  apply P.cover.assemble A B loc
  obtain ⟨b,f,g⟩ := d
  exact ⟨b,neg b f g⟩
end Italian

namespace Italian
structure Slopes (R : Type) [CommRing R] where
  c : Fin 4 → R
  good : ∀ i j, i ≠ j → IsUnit (c i - c j)
namespace Slopes
variable {R : Type} [CommRing R] (S : Slopes R)
def value (b : R × R) (i : Fin 4) := b.1 + S.c i * b.2

theorem intersect {i j : Fin 4} (ne : i ≠ j) (x y : R) :
    ∃! b : R × R, S.value b i = x ∧ S.value b j = y := by
  obtain ⟨u,e⟩ := S.good i j ne
  let t := (↑u⁻¹ : R)*(x-y)
  have q : (S.c i-S.c j)*t = x-y := by
    unfold t
    rw [← e,← mul_assoc,Units.mul_inv,one_mul]
  refine ⟨(x-S.c i*t,t),⟨by simp [value],?_⟩,?_⟩
  · simp only [value]
    linear_combination -q
  rintro ⟨a,b⟩ ⟨h,g⟩
  simp only [value] at h g
  have r : b=t := by
    apply (S.good i j ne).mul_left_cancel
    rw [q]
    linear_combination h - g
  subst b
  exact Prod.ext (eq_sub_of_add_eq h) rfl

theorem vertical (i : Fin 4) (x y : R) :
    ∃! b : R × R, S.value b i = x ∧ b.2 = y := by
  refine ⟨(x-S.c i*y,y),⟨by simp [value],rfl⟩,?_⟩
  rintro ⟨a,b⟩ ⟨h,rfl⟩
  exact Prod.ext (eq_sub_of_add_eq h) rfl
end Slopes

def four {F : Type} [Field F] (e : Fin 4 ↪ F) : Slopes F :=
  ⟨e,fun _ _ ne => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (e.injective.ne ne))⟩

def modSlopes (k : ℕ) (h : k%6=1 ∨ k%6=5) : Slopes (ZMod k) := by
  have two : IsUnit (2 : ZMod k) := by
    convert (ZMod.isUnit_iff_coprime 2 k).mpr _ using 1
    rw [Nat.coprime_two_left]
    exact ⟨k/2,by omega⟩
  have three : IsUnit (3 : ZMod k) := by
    convert (ZMod.isUnit_iff_coprime 3 k).mpr _ using 1
    apply (Nat.prime_three.coprime_iff_not_dvd).mpr
    omega
  refine ⟨![0,1,2,3],?_⟩
  intro i j ne
  fin_cases i <;> fin_cases j <;> norm_num at *
  all_goals assumption
end Italian

namespace Italian.Slopes
abbrev Point (R T : Type) := (Fin 4 × R) ⊕ T
abbrev Idx (R : Type) := Option (Fin 4) ⊕ (R × R)
variable {R T : Type} [CommRing R] (S : Slopes R) (e : T ↪ R)
def group : Point R T → Option (Fin 4)
  | .inl (i,_) => some i
  | .inr _ => none
def through (b : R × R) : Point R T → Prop
  | .inl (i,x) => S.value b i = x
  | .inr t => b.2 = e t

theorem common (x y : Point R T) (h : group x ≠ group y) :
    ∃! b, S.through e b x ∧ S.through e b y := by
  rcases x with ⟨i,x⟩|u <;> rcases y with ⟨j,y⟩|v
  · exact S.intersect (i:=i) (j:=j) (fun q => h (congrArg some q)) x y
  · exact S.vertical i x (e v)
  · simp only [through, and_comm]
    exact S.vertical j y (e u)
  exact False.elim (h rfl)
theorem same {x y : Point R T} {b : R × R} (h : group x = group y)
    (a : S.through e b x) (d : S.through e b y) : x=y := by
  rcases x with ⟨i,x⟩|u <;> rcases y with ⟨j,y⟩|v <;> simp [group,through] at *
  · subst j
    exact ⟨rfl,a.symm.trans d⟩
  exact e.injective (a.symm.trans d)

def contains : Idx R → Point R T → Prop
  | .inl i, x => group x = i
  | .inr b, x => S.through e b x
def full : Idx R → Prop
  | .inl _ => True
  | .inr _ => False

theorem partition (x y : Point R T) :
    ∃! i, S.contains e i x ∧ S.contains e i y ∧ (full i ∨ x ≠ y) := by
  by_cases h : group x = group y
  · refine ⟨.inl (group x),⟨rfl,h.symm,.inl trivial⟩,?_⟩
    rintro (i|b) ⟨a,d,f⟩
    · exact congrArg Sum.inl (Eq.symm (show group x = i from a))
    exact False.elim ((f.resolve_left (fun w => w)) (S.same e (b:=b) h a d))
  obtain ⟨b,⟨a,d⟩,u⟩ := S.common e x y h
  refine ⟨.inr b,⟨a,d,.inr (fun w => h (congrArg group w))⟩,?_⟩
  rintro (i|c) ⟨s,t,_⟩
  · exact False.elim (h ((show group x = i from s).trans (Eq.symm t)))
  exact congrArg Sum.inr (u c ⟨s,t⟩)
end Italian.Slopes

namespace Italian.Slopes
variable {R T : Type} [CommRing R] [Fintype R] [Fintype T] (S : Slopes R) (e : T ↪ R)
open Classical in
noncomputable def pts (i : Idx R) := Finset.univ.filter (S.contains e i)
theorem mem (i : Idx R) (x : Point R T) : x ∈ S.pts e i ↔ S.contains e i x := by
  classical
  simp [pts]
theorem regular (i : Fin 4) :
    (S.pts e (.inl (some i))).card = Fintype.card R := by
  symm
  rw [← Finset.card_univ]
  apply Finset.card_bij (fun r _ => Sum.inl (i,r))
  · intro r _
    exact (S.mem e _ _).mpr rfl
  · simp
  rintro (⟨j,r⟩|u) h <;> simp [mem,contains,group] at h
  subst j
  exact ⟨r,Finset.mem_univ _,rfl⟩
theorem short :
    (S.pts e (.inl none)).card = Fintype.card T := by
  symm
  rw [← Finset.card_univ]
  apply Finset.card_bij (fun r _ => Sum.inr r)
  · intro r _
    exact (S.mem e _ _).mpr rfl
  · simp
  rintro (⟨j,r⟩|u) h
  · simp [mem,contains,group] at h
  exact ⟨u,Finset.mem_univ _,rfl⟩

theorem transversal (b : R × R) :
    (S.pts e (.inr b)).card = 4 ∨ (S.pts e (.inr b)).card = 5 := by
  classical
  let f : Fin 4 → Point R T := fun i => .inl (i,S.value b i)
  let U := Finset.univ.image f
  have u : U.card = 4 := by
    rw [show U=Finset.univ.image f from rfl,Finset.card_image_of_injective _ (by
      intro i j eq
      exact congrArg Prod.fst (Sum.inl.inj eq : (i,S.value b i)=(j,S.value b j)))]
    simp
  have a : U ⊆ S.pts e (.inr b) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (S.mem e _ _).mpr rfl
  have d : ∀ x ∈ S.pts e (.inr b) \ U, ∃ t, x=Sum.inr t ∧ b.2=e t := by
    rintro (⟨i,r⟩|t) hx
    · obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hx
      have w : S.value b i = r := (S.mem e _ _).mp m
      subst r
      exact False.elim (n (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    exact ⟨t,rfl,(S.mem e _ _).mp (Finset.mem_sdiff.mp hx).1⟩
  have q : (S.pts e (.inr b) \ U).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨t,rfl,s⟩ := d x hx
    obtain ⟨v,rfl,r⟩ := d y hy
    exact congrArg Sum.inr (e.injective (s.symm.trans r))
  rw [Finset.card_sdiff_of_subset a] at q
  have w := Finset.card_le_card a
  omega
end Italian.Slopes

namespace Italian
def Realize (k : ℕ) := ∃ (R : Type) (_ : CommRing R) (_ : Fintype R),
  Fintype.card R = k ∧ Nonempty (Slopes R)
theorem power (p m : ℕ) [Fact (Nat.Prime p)] (h : m ≠ 0) (l : 4 ≤ p^m) :
    Realize (p^m) := by
  let F := GaloisField p m
  let : Fintype F := Fintype.ofFinite _
  have s : Fintype.card F = p^m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m h
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,s]; exact l)
  exact ⟨F,inferInstance,inferInstance,s,⟨four e⟩⟩
theorem realize {k : ℕ} (v : valid k) : Realize k := by
  have m : ∀ l, 5 ≤ l → (l%6=1 ∨ l%6=5) → Realize l := by
    intro l h u
    have : NeZero l := ⟨by omega⟩
    exact ⟨ZMod l,inferInstance,inferInstance,ZMod.card l,⟨modSlopes l u⟩⟩
  rcases v with ⟨a,b|b|rfl|rfl|rfl⟩
  · exact m _ a (.inl b)
  · exact m _ a (.inr b)
  · exact power 2 3 (by decide) (by decide)
  · exact power 3 2 (by decide) (by decide)
  · exact power 2 4 (by decide) (by decide)
end Italian

namespace Italian
def lat {n : ℕ} (f : Fin n → Fin n → Fin n) : Cube (Fin n) :=
  fun i j k => if f i j = k then 1 else 0
theorem tiny {n : ℕ} (l : n < 5) {A B : Cube (Fin n)}
    (h : Square A ∧ Square B ∧ Orth A B) : Enough n :=
  ⟨A,B,h.1,h.2.1,h.2.2,fun x => False.elim (by omega)⟩
local instance {n : ℕ} (f : Fin n → ℤ) : Decidable (Line f) := by unfold Line; infer_instance
local instance {n : ℕ} (A : Cube (Fin n)) : Decidable (Square A) := by unfold Square; infer_instance
local instance {n : ℕ} (A B : Cube (Fin n)) : Decidable (Orth A B) := by unfold Orth; infer_instance
theorem short_enough (t : ℕ) (l : t < 5) (q : t ≠ 2) : Enough t := by
  rcases (show t=0 ∨ t=1 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl
  · apply tiny l (A:=fun _ _ _ => 0) (B:=fun _ _ _ => 0)
    decide +kernel
  · apply tiny l (A:=fun _ _ _ => 1) (B:=fun _ _ _ => 1)
    decide +kernel
  · apply tiny l (A:=lat (fun i j => i+j)) (B:=lat (fun i j => i-j))
    decide +kernel
  · apply tiny l (A:=lat f4) (B:=lat g4)
    decide +kernel
end Italian

namespace Italian
namespace Slopes
variable {R T : Type} [CommRing R] [Fintype R] [Fintype T] (S : Slopes R) (e : T ↪ R)
noncomputable def design {n : ℕ} (a : Point R T ≃ Fin n) : Plan (Fin n) (Idx R) where
  pts i := (S.pts e i).map a.toEmbedding
  full := full
  part x y := by
    have h := S.partition e (a.symm x) (a.symm y)
    have u (i : Idx R) (z : Fin n) :
        z ∈ (S.pts e i).map a.toEmbedding ↔ S.contains e i (a.symm z) := by
      rw [← S.mem,Finset.mem_map]
      constructor
      · rintro ⟨w,g,rfl⟩
        change a.symm (a w) ∈ _
        simpa using g
      exact fun g => ⟨_,g,a.apply_symm_apply z⟩
    simp only [u]
    simpa only [ne_eq,Equiv.apply_eq_iff_eq] using h
include S e in
theorem make {n : ℕ} (a : Point R T ≃ Fin n)
    (hr : Enough (Fintype.card R)) (ht : Enough (Fintype.card T))
    (l : 5 ≤ Fintype.card R) : Has (Fin n) := by
  apply (S.design e a).finish
  · rintro ((_ | i)|b) f
    · simpa only [Plan.size,design,Finset.card_map,S.short] using ht
    · simpa only [Plan.size,design,Finset.card_map,S.regular] using hr
    exact False.elim f
  · rintro (i|b) f
    · exact False.elim (f trivial)
    simpa only [Plan.size,design,Finset.card_map] using S.transversal e b
  refine ⟨.inl (some 0),trivial,?_⟩
  simpa only [Plan.size,design,Finset.card_map,S.regular] using l
end Slopes

theorem step (k t : ℕ) (v : valid k) (lt : t ≤ k) (q : t ≠ 2)
    (hk : Has (Fin k)) (ht : 5 ≤ t → Has (Fin t)) : Has (Fin (4*k+t)) := by
  obtain ⟨R,inst,ft,u,⟨S⟩⟩ := realize v
  obtain ⟨e⟩ : Nonempty (Fin t ↪ R) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,u]; exact lt)
  let a : Slopes.Point R (Fin t) ≃ Fin (4*k+t) :=
    Fintype.equivFinOfCardEq (by simp [Slopes.Point,u])
  apply S.make e a
  · rw [u]
    exact enough_of_has hk
  · rw [Fintype.card_fin]
    by_cases h : 5 ≤ t
    · exact enough_of_has (ht h)
    exact short_enough _ (by omega) q
  rw [u]
  exact v.1
theorem all_orders (h : ∀ n, seed n → Has (Fin n)) :
    ∀ n, 5 ≤ n → Has (Fin n) :=
  Italian.induction (fun n => Has (Fin n)) h step
end Italian
