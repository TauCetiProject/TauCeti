/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import TauCeti.Combinatorics.Enumerative.Rook.Ferrers

/-!
# Worked examples: rook numbers of small Ferrers boards

* The board with column heights `1, 2, 4` has rook numbers `1, 7, 10, 2`, and its factorization is
  `(x)₃ + 7 (x)₂ + 10 x + 2 = (x + 1) (x + 1) (x + 2)`.
* The square with two rows and two columns, the diagram with rows `3, 1` and the diagram with rows
  `2, 1, 1` are rook equivalent. They are given here by their column heights, padded to three
  columns.
* The factorization needs weakly increasing column heights: it fails for the heights `2, 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.4.
-/

namespace TauCeti

open Finset Polynomial

/-- The rook numbers of the board with column heights `1, 2, 4`. -/
example : (columnBoard ![1, 2, 4]).rookNumber 1 = 7 ∧ (columnBoard ![1, 2, 4]).rookNumber 2 = 10 ∧
    (columnBoard ![1, 2, 4]).rookNumber 3 = 2 := by
  -- Remove the last column three times.
  have h₃ := rookNumber_columnBoard_succ_add_mul ![1, 2, 4] (by decide)
  have h₂ := rookNumber_columnBoard_succ_add_mul (![1, 2, 4] ∘ Fin.castSucc) (by decide)
  have h₁ := rookNumber_columnBoard_succ_add_mul ((![1, 2, 4] ∘ Fin.castSucc) ∘ Fin.castSucc)
    (by decide)
  have h₀ (k : ℕ) (b : Fin 0 → ℕ) : (columnBoard b).rookNumber (k + 1) = 0 :=
    rookNumber_columnBoard_eq_zero_of_lt b k.succ_pos
  have a₁ := h₁ 0
  have a₂ := h₁ 1
  have a₃ := h₁ 2
  have b₁ := h₂ 0
  have b₂ := h₂ 1
  have b₃ := h₂ 2
  have c₁ := h₃ 0
  have c₂ := h₃ 1
  have c₃ := h₃ 2
  simp [h₀] at a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ ⊢
  omega

/-- The factorization for the column heights `1, 2, 4`. -/
example : ∑ k ∈ range 4, ((columnBoard ![1, 2, 4]).rookNumber k : ℤ[X]) *
    descPochhammer ℤ (3 - k) = (X + 1) * (X + 1) * (X + 2) := by
  rw [sum_rookNumber_mul_descPochhammer_columnBoard ℤ (by decide)]
  simp [Fin.prod_univ_three]
  norm_num

/-- The square with rows `2, 2` and the diagram with column heights `3, 1`, whose rows are
`2, 1, 1`, are rook equivalent. -/
example (k : ℕ) : (columnBoard ![0, 2, 2]).rookNumber k = (columnBoard ![0, 1, 3]).rookNumber k :=
  (rookNumber_columnBoard_eq_iff (by decide) (by decide)).2 (by decide) k

/-- The square with rows `2, 2` and the diagram with column heights `2, 1, 1`, whose rows are
`3, 1`, are rook equivalent. -/
example (k : ℕ) : (columnBoard ![0, 2, 2]).rookNumber k = (columnBoard ![1, 1, 2]).rookNumber k :=
  (rookNumber_columnBoard_eq_iff (by decide) (by decide)).2 (by decide) k

/-- The diagrams with column heights `4` and `3, 1`, whose rows are `1, 1, 1, 1` and `2, 1, 1`, have
four cells each, but are not rook equivalent. -/
example : ¬ ∀ k, (columnBoard ![0, 4]).rookNumber k = (columnBoard ![1, 3]).rookNumber k := by
  rw [rookNumber_columnBoard_eq_iff (by decide) (by decide)]
  decide

/-- The factorization fails for the heights `2, 0`, which are not weakly increasing. -/
example : ∑ k ∈ range 3, ((columnBoard ![2, 0]).rookNumber k : ℤ[X]) * descPochhammer ℤ (2 - k) ≠
    ∏ i : Fin 2, (X + C (((![2, 0] : Fin 2 → ℕ) i : ℤ) - (i : ℕ))) := by
  have h₂ : (columnBoard ![2, 0]).rookNumber 2 = 0 :=
    rookNumber_eq_zero_of_card_image_snd_lt <| Nat.lt_succ_iff.2 <| card_le_one.2 <| by
      simp [Fin.forall_fin_two]
  intro h
  -- At `x = 0` the two sides are `0` and `-2`.
  have := congrArg (eval 0) h
  simp [sum_range_succ, Fin.prod_univ_two, h₂, descPochhammer_succ_right] at this

end TauCeti
