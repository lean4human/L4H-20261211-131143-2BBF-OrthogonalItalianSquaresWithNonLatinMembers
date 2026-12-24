import Construction

namespace Italian
def digit (b : Bool) : ℤ := if b then 1 else 0
theorem scan_line {n : ℕ} (f : Fin n → ℤ) (g : ℕ → Bool)
    (a : g 0 = false) (b : g n = true)
    (d : ∀ i : Fin n, f i = digit (g (i.val+1)) - digit (g i.val)) : Line f := by
  constructor
  · simp_rw [d]
    have t := Finset.sum_range_sub (fun i => digit (g i)) n
    rw [← Fin.sum_univ_eq_sum_range] at t
    simpa [a,b,digit] using t
  intro i j lt ni nj mid
  have step : ∀ u : ℕ, i.val < u → u < j.val → g (u+1) = g u := by
    intro u hu uj
    have s := mid ⟨u,by omega⟩ hu uj
    rw [d] at s
    change digit (g (u+1)) - digit (g u) = 0 at s
    cases h : g (u+1) <;> cases r : g u <;> simp [digit,h,r] at s ⊢
  have e : ∀ u, i.val < u → u ≤ j.val → g u = g (i.val+1) := by
    intro u
    induction u with
    | zero => omega
    | succ u ih =>
      intro lo hi
      by_cases v : u=i.val
      · rw [v]
      rw [step u (by omega) (by omega)]
      exact ih (by omega) (by omega)
  have w := e j.val lt le_rfl
  rw [d] at ni
  rw [d,w] at nj
  rw [d,d,w]
  unfold digit at *
  split_ifs at * <;> omega
end Italian

namespace Italian
def sgn (p q x : ℕ) := digit (p.testBit x) - digit (q.testBit x)
def jump (W p q u v : ℕ) :=
  ((u ^^^ v) &&& v &&& W) = p ∧ ((u ^^^ v) &&& u &&& W) = q
instance (W p q u v : ℕ) : Decidable (jump W p q u v) := by unfold jump; infer_instance

theorem jumps {W p q u v x : ℕ} (h : jump W p q u v) (w : W.testBit x = true) :
    sgn p q x = digit (v.testBit x) - digit (u.testBit x) := by
  unfold sgn
  rw [← h.1,← h.2]
  simp only [Nat.testBit_and,Nat.testBit_xor,w]
  cases u.testBit x <;> cases v.testBit x <;> decide

def pos (n i j : ℕ) := (n+1)*i+j
structure Frame where
  W : ℕ
  L : ℕ
  R : ℕ
  U : ℕ
  D : ℕ
def validFrame (n : ℕ) (F : Frame) :=
  (∀ i j : Fin n, F.W.testBit (pos n i j) = true) ∧
  (∀ i : Fin n, F.L.testBit (pos n i 0) = true ∧ F.R.testBit (pos n i n) = true ∧
    F.U.testBit (pos n 0 i) = true ∧ F.D.testBit (pos n n i) = true)
instance (n : ℕ) (F : Frame) : Decidable (validFrame n F) := by unfold validFrame; infer_instance

structure Masks where
  p : ℕ → ℕ
  q : ℕ → ℕ
  row : ℕ → ℕ
  col : ℕ → ℕ
  acc : ℕ → ℕ
def Masks.cube (M : Masks) (n : ℕ) : Cube (Fin n) :=
  fun i j k => sgn (M.p k) (M.q k) (pos n i j)
def validLayer (n : ℕ) (F : Frame) (M : Masks) (k : ℕ) :=
  (M.row k &&& F.L) = 0 ∧ (M.row k &&& F.R) = F.R ∧
  (M.col k &&& F.U) = 0 ∧ (M.col k &&& F.D) = F.D ∧
  jump F.W (M.p k) (M.q k) (M.row k) (M.row k >>> 1) ∧
  jump F.W (M.p k) (M.q k) (M.col k) (M.col k >>> (n+1)) ∧
  jump F.W (M.p k) (M.q k) (M.acc k) (M.acc (k+1))
instance (n : ℕ) (F : Frame) (M : Masks) (k : ℕ) : Decidable (validLayer n F M k) := by
  unfold validLayer
  infer_instance
def validMasks (n : ℕ) (F : Frame) (M : Masks) :=
  M.acc 0 = 0 ∧ M.acc n = F.W ∧ ∀ k : Fin n, validLayer n F M k
instance (n : ℕ) (F : Frame) (M : Masks) : Decidable (validMasks n F M) := by
  unfold validMasks
  infer_instance
end Italian

namespace Italian
theorem bit0 {u a x : ℕ} (h : (u &&& a) = 0) (e : a.testBit x = true) :
    u.testBit x = false := by
  have w := congrArg (fun z : ℕ => z.testBit x) h
  simpa [Nat.testBit_and,e] using w
theorem bit1 {u a x : ℕ} (h : (u &&& a) = a) (e : a.testBit x = true) :
    u.testBit x = true := by
  have w := congrArg (fun z : ℕ => z.testBit x) h
  simpa [Nat.testBit_and,e] using w
theorem valid_square {n : ℕ} {F : Frame} {M : Masks} (g : validFrame n F)
    (h : validMasks n F M) : Square (M.cube n) := by
  constructor
  · intro i j k
    unfold Masks.cube sgn digit
    split_ifs <;> omega
  refine ⟨?_,?_,?_⟩
  · intro i k
    obtain ⟨a,b,_,_,r,_,_⟩ := h.2.2 k
    apply scan_line _ (fun j => (M.row k).testBit (pos n i j))
      (bit0 a (g.2 i).1) (bit1 b (g.2 i).2.1)
    intro j
    have w := jumps r (g.1 i j)
    rw [Nat.testBit_shiftRight,show 1 + pos n i j = pos n i (j.val+1) by unfold pos; omega] at w
    exact w
  · intro j k
    obtain ⟨_,_,a,b,_,r,_⟩ := h.2.2 k
    apply scan_line _ (fun i => (M.col k).testBit (pos n i j))
      (bit0 a (g.2 j).2.2.1) (bit1 b (g.2 j).2.2.2)
    intro i
    have w := jumps r (g.1 i j)
    rw [Nat.testBit_shiftRight,show n+1 + pos n i j = pos n (i.val+1) j by unfold pos; ring] at w
    exact w
  intro i j
  apply scan_line _ (fun k => (M.acc k).testBit (pos n i j))
  · simp [h.1]
  · rw [h.2.1]; exact g.1 i j
  intro k
  exact jumps (h.2.2 k).2.2.2.2.2.2 (g.1 i j)
end Italian

namespace Italian
def plus (a b c d : ℕ) := ((a ^^^ b) &&& (c ^^^ d)) &&& ((a &&& c) ||| (b &&& d))
def minus (a b c d : ℕ) := ((a ^^^ b) &&& (c ^^^ d)) &&& ((a &&& d) ||| (b &&& c))
theorem mul_sgn (a b c d x : ℕ) :
    sgn a b x * sgn c d x = sgn (plus a b c d) (minus a b c d) x := by
  simp only [sgn,plus,minus,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
  cases a.testBit x <;> cases b.testBit x <;> cases c.testBit x <;> cases d.testBit x <;> decide

def inside (n z : ℕ) := z/(n+1) < n ∧ z%(n+1) < n
instance (n z : ℕ) : Decidable (inside n z) := by unfold inside; infer_instance
def mass (n p : ℕ) : ℤ := ∑ i : Fin n, ∑ j : Fin n, digit (p.testBit (pos n i j))
theorem unique_pos {n : ℕ} (i j u v : Fin n) (h : pos n i j = pos n u v) :
    i=u ∧ j=v := by
  have a (x y : Fin n) : pos n x y % (n+1) = y := by
    unfold pos
    rw [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  have q : j=v := Fin.ext (by rw [← a i j,← a u v,h])
  subst v
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+1) (Nat.add_right_cancel h)),rfl⟩
theorem one_mass {n z : ℕ} (h : inside n z) : mass n (2^z) = 1 := by
  let i : Fin n := ⟨_,h.1⟩
  let j : Fin n := ⟨_,h.2⟩
  have e : z = pos n i j := (Nat.div_add_mod z (n+1)).symm
  have s (u v : Fin n) : z = pos n u v ↔ i=u ∧ j=v :=
    ⟨fun w => unique_pos i j u v (e.symm.trans w),by rintro ⟨rfl,rfl⟩; exact e⟩
  unfold mass
  simp only [Nat.testBit_two_pow,digit,decide_eq_true_eq,s,ite_and]
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hne
    simp [Ne.symm hne]
  simp
theorem two_mass {n a b : ℕ} (u : inside n a) (v : inside n b) (d : a≠b) :
    mass n ((2^a) ||| (2^b)) = 2 := by
  have add (x : ℕ) : digit (((2^a) ||| (2^b) : ℕ).testBit x) =
      digit ((2^a : ℕ).testBit x) + digit ((2^b : ℕ).testBit x) := by
    simp only [Nat.testBit_or,Nat.testBit_two_pow,digit]
    by_cases h : a=x <;> by_cases r : b=x <;> simp_all
  unfold mass
  simp_rw [add,Finset.sum_add_distrib]
  change mass n (2^a) + mass n (2^b) = 2
  rw [one_mass u,one_mass v]
  decide
end Italian

namespace Italian
def test (n p q a b c : ℕ) :=
  inside n a ∧ ((p = 2^a ∧ q=0) ∨
    (inside n b ∧ a≠b ∧ p=((2^a) ||| (2^b)) ∧ inside n c ∧ q=2^c))
instance (n p q a b c : ℕ) : Decidable (test n p q a b c) := by unfold test; infer_instance
theorem test_sum {n p q a b c : ℕ} (h : test n p q a b c) :
    (∑ i : Fin n, ∑ j : Fin n, sgn p q (pos n i j)) = 1 := by
  simp only [sgn,Finset.sum_sub_distrib]
  change mass n p - mass n q = 1
  rcases h with ⟨u,⟨rfl,rfl⟩|⟨v,d,rfl,w,rfl⟩⟩
  · rw [one_mass u]
    simp [mass,digit]
  rw [two_mass u v d,one_mass w]
  decide

def dots (n : ℕ) (A B : Masks) (w : ℕ → ℕ → ℕ × ℕ × ℕ) :=
  ∀ k l : Fin n, test n (plus (A.p k) (A.q k) (B.p l) (B.q l))
    (minus (A.p k) (A.q k) (B.p l) (B.q l)) (w k l).1 (w k l).2.1 (w k l).2.2
instance (n : ℕ) (A B : Masks) (w : ℕ → ℕ → ℕ × ℕ × ℕ) : Decidable (dots n A B w) := by
  unfold dots
  infer_instance

theorem certify {n : ℕ} (F : Frame) (A B : Masks) (w : ℕ → ℕ → ℕ × ℕ × ℕ)
    (i j k : Fin n) (h : validFrame n F) (a : validMasks n F A) (b : validMasks n F B)
    (o : dots n A B w) (neg : A.cube n i j k = -1) : Has (Fin n) := by
  refine ⟨_,_,valid_square h a,valid_square h b,?_,i,j,k,.inl neg⟩
  intro x y
  simp only [Masks.cube,mul_sgn]
  exact test_sum (o x y)
end Italian
