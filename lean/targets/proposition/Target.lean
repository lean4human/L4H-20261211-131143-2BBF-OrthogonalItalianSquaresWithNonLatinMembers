import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let Cube := Fin n → Fin n → Fin n → ℤ
    let line (f : Fin n → ℤ) : Prop :=
      Finset.sum (Finset.univ : Finset (Fin n)) f = 1 ∧
      (∀ a b : Fin n, a < b → f a ≠ 0 → f b ≠ 0 →
        (∀ c : Fin n, a < c → c < b → f c = 0) → f a ≠ f b)
    let italian (A : Cube) : Prop :=
      (∀ i j k : Fin n, A i j k = (-1 : ℤ) ∨ A i j k = 0 ∨ A i j k = 1) ∧
      (∀ i k : Fin n, line (fun j => A i j k)) ∧
      (∀ j k : Fin n, line (fun i => A i j k)) ∧
      (∀ i j : Fin n, line (fun k => A i j k))
    let latin (A : Cube) : Prop :=
      ∀ i j k : Fin n, A i j k ≠ (-1 : ℤ)
    let orthogonal (A B : Cube) : Prop :=
      ∀ k l : Fin n,
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin n)) (fun j =>
            A i j k * B i j l)) = 1
    ∃ A B : Cube, italian A ∧ italian B ∧ orthogonal A B ∧
      (¬ latin A ∨ ¬ latin B)
