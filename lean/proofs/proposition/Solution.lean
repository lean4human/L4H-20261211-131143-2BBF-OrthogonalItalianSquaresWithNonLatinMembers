import Target
import SmallOrders
import MediumOrder
import LargeOrder

open Italian

theorem Base.complete (n : ℕ) (s : seed n) : Has (Fin n) := by
  have h : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 22 ∨ n = 26 ∨ n = 27 ∨ n = 30 ∨ n = 46 ∨ n = 66 := by unfold seed at s; omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact S5.base
  · exact S6.base
  · exact S7.base
  · exact S8.base
  · exact S9.base
  · exact S10.base
  · exact S11.base
  · exact S12.base
  · exact S13.base
  · exact S14.base
  · exact S15.base
  · exact S16.base
  · exact S17.base
  · exact S18.base
  · exact S19.base
  · exact S22.base
  · exact S26.base
  · exact S27.base
  · exact S30.base
  · exact S46.base
  · exact S66.base

theorem wishpool_solution : wishpool_target_prop := by
  have bases := Base.complete
  intro n hn
  obtain ⟨A,B,a,b,o,i,j,k,h⟩ := all_orders bases n hn
  refine ⟨A,B,a,b,o,?_⟩
  rcases h with h|h
  · exact .inl (fun e => e i j k h)
  exact .inr (fun e => e i j k h)
