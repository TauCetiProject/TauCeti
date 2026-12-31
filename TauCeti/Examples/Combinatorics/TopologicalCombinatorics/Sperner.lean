/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.LeastNonzeroLabel
public import TauCeti.Combinatorics.TopologicalCombinatorics.Enumeration
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.TopologicalCombinatorics.Sperner

/-!
# Examples of staircase subdivisions and Sperner labellings

Small cases of the staircase subdivision of the scaled simplex and of Sperner's lemma on it.

* The numbers of grid points and of cells for `n = 1, 2, 3` and `N ≤ 4`.
* For `n = 1` the cells are the `N` unit segments of `[0, N]` (`kuhnCells_one`).
* For `n = 2` and `N = 2` the six grid points (`simplexGrid_two_two`) with their owners, and the
  four cells.
* The labelling by the least nonzero coordinate for `n = 2` and `N = 2`: its only fully labelled
  cell has the vertices `(0, 0, 2)`, `(0, 1, 1)`, `(1, 0, 1)`, with the owners `0, 1, 2` and the
  labels `2, 1, 0`.
* Changing the label of the one point `(0, 0, 2)` to `0` violates the Sperner condition only there,
  and leaves no fully labelled cell.
* For `N = 0` there is no Sperner labelling.

## References

* F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math. Monthly 106 (1999),
  930–942, §§2–3.
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4 (1960), 518–524.
-/

public section

open Finset TauCeti.TopologicalCombinatorics

namespace TauCeti.Examples.TopologicalCombinatorics

/-! ### Grid points and cells -/

/-- The numbers of grid points for `n = 1, 2, 3` (rows) and `N = 0, …, 4` (columns). -/
example : (fun (n : Fin 3) (N : Fin 5) => #(simplexGrid (n + 1) N)) =
    ![![1, 2, 3, 4, 5], ![1, 3, 6, 10, 15], ![1, 4, 10, 20, 35]] := by
  simp only [card_simplexGrid]
  decide

/-- The numbers of cells for `n = 1, 2, 3` (rows) and `N = 0, …, 4` (columns). -/
example : (fun (n : Fin 3) (N : Fin 5) => #(kuhnCells (n + 1) N)) =
    ![![0, 1, 2, 3, 4], ![0, 1, 4, 9, 16], ![0, 1, 8, 27, 64]] := by
  simp only [card_kuhnCells]
  decide

/-- For `n = 1` the staircase from `(k, N - k)` is the unit segment to `(k + 1, N - k - 1)`. -/
theorem kuhnVertex_segment (N k : ℤ) :
    kuhnVertex ![k, N - k] 1 = ![![k, N - k], ![k + 1, N - k - 1]] := by
  refine (eq_kuhnVertex (f := ![![k, N - k], ![k + 1, N - k - 1]]) rfl fun t => ?_).symm
  ext i
  fin_cases t; fin_cases i <;> simp [kuhnStep_apply, sub_eq_add_neg]

/-- For `n = 1` the cells are the `N` unit segments: the base points are `(k, N - k)` for
`k < N`, and there is only one order of the single step. -/
theorem kuhnCells_one (N : ℕ) :
    kuhnCells 1 N = (range N).image fun k : ℕ => (![(k : ℤ), N - k], 1) := by
  refine (eq_of_subset_of_card_le (image_subset_iff.2 fun k hk => ?_) ?_).symm
  · have := mem_range.1 hk
    refine mem_kuhnCells.2 ⟨fun t i => ?_, by simp⟩
    rw [kuhnVertex_segment]
    fin_cases t <;> fin_cases i <;> simp <;> omega
  · rw [card_kuhnCells, pow_one, card_image_of_injective _ fun k l h => ?_, card_range]
    simpa using congrFun (Prod.ext_iff.1 h).1 0

/-- The six grid points for `n = 2` and `N = 2`. -/
theorem simplexGrid_two_two : simplexGrid 2 2 =
    {![0, 0, 2], ![0, 1, 1], ![1, 0, 1], ![0, 2, 0], ![1, 1, 0], ![2, 0, 0]} := by
  refine (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mem_simplexGrid, Fin.forall_fin_succ, Fin.sum_univ_succ]
  · rw [card_simplexGrid]
    decide

/-- The owners of these six points. -/
example : kuhnOwner ∘ ![![0, 0, 2], ![0, 1, 1], ![1, 0, 1], ![0, 2, 0], ![1, 1, 0], ![2, 0, 0]] =
    ![0, 1, 2, 2, 0, 1] := by
  ext i
  rw [← Int.natCast_inj, Function.comp_apply, val_kuhnOwner]
  fin_cases i <;> simp [Fin.sum_univ_succ]

/-- The owner of `(x₀, x₁, x₂)` is `2 x₀ + x₁` modulo `3`. -/
example (a b c : ℤ) : ((kuhnOwner ![a, b, c]).val : ℤ) = (2 * a + b) % 3 := by
  simp [val_kuhnOwner, Fin.sum_univ_succ]

/-- The four cells for `n = 2` and `N = 2`. Each of the three that take
their steps in decreasing order contains one corner of the subdivided triangle. The fourth, with
base point `(0, 1, 1)` and its steps in increasing order, is the inner triangle. -/
example : kuhnCells 2 2 = {(![0, 0, 2], Equiv.swap 0 1), (![0, 1, 1], 1),
    (![0, 1, 1], Equiv.swap 0 1), (![1, 0, 1], Equiv.swap 0 1)} := by
  refine (eq_of_subset_of_card_le (fun c hc => ?_) ?_).symm
  · simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      (simp only [mem_kuhnCells, kuhnVertex_apply]; decide)
  · rw [card_kuhnCells]
    decide

/-! ### The labelling by the least nonzero coordinate -/

/-- For `n = 2` and `N = 2` the only cell that is fully labelled by the least nonzero coordinate has
the base point `(0, 0, 2)` and takes its two steps in decreasing order. -/
example : fullyLabelledCells 2 2 leastNonzeroLabel = {(![0, 0, 2], Equiv.swap 0 1)} := by
  rw [fullyLabelledCells_leastNonzeroLabel two_pos]
  decide

/-- The vertices of that cell are `(0, 0, 2)`, `(0, 1, 1)` and `(1, 0, 1)`. -/
example : kuhnVertex ![0, 0, 2] (Equiv.swap 0 1) =
    ![![0, 0, 2], ![0, 1, 1], ![1, 0, 1]] := by
  refine (eq_kuhnVertex (f := ![![0, 0, 2], ![0, 1, 1], ![1, 0, 1]]) rfl fun k => ?_).symm
  ext i
  fin_cases k <;> fin_cases i <;> simp [kuhnStep_apply]

/-- The owners of these three vertices are `0, 1, 2`. -/
example : kuhnOwner ![0, 0, 2] = 0 ∧ kuhnOwner ![0, 1, 1] = 1 ∧ kuhnOwner ![1, 0, 1] = 2 := by
  simp [Fin.ext_iff, ← Int.natCast_inj, val_kuhnOwner, Fin.sum_univ_succ]

/-- The labels of these three vertices are `2, 1, 0`. -/
example : leastNonzeroLabel ![0, 0, 2] = 2 ∧ leastNonzeroLabel ![0, 1, 1] = 1 ∧
    leastNonzeroLabel ![1, 0, 1] = 0 := by
  simp only [leastNonzeroLabel_eq_iff]
  decide

/-- The count of fully labelled cells in Sperner's lemma can be `1` for every `n` and `N > 0`, so
the lower bound that follows from its being odd is the best possible. -/
example {n N : ℕ} (hN : 0 < N) :
    IsLeast {k | ∃ lab, IsSpernerLabelling n N lab ∧ #(fullyLabelledCells n N lab) = k} 1 :=
  ⟨⟨_, isSpernerLabelling_leastNonzeroLabel hN, by simp [fullyLabelledCells_leastNonzeroLabel hN]⟩,
    fun _ ⟨_, h, hk⟩ => hk ▸ (odd_card_fullyLabelledCells h).pos⟩

/-! ### The Sperner condition is needed -/

/-- For `n = 2` and `N = 2`, give `(0, 1, 1)` and `(0, 2, 0)` the label `1` and the four other grid
points the label `0`. Only `(0, 0, 2)` violates the Sperner condition. -/
example : ∀ x ∈ simplexGrid 2 2, x (Function.update leastNonzeroLabel ![0, 0, 2] 0 x) = 0 ↔
    x = ![0, 0, 2] := by
  refine (Function.forall_update_iff _ fun x j => x ∈ simplexGrid 2 2 →
    (x j = 0 ↔ x = ![0, 0, 2])).2 ⟨by simp, fun x h hx => iff_of_false ?_ h⟩
  exact isSpernerLabelling_iff.1 (isSpernerLabelling_leastNonzeroLabel two_pos) x hx

/-- With these labels no cell is fully labelled. -/
example : fullyLabelledCells 2 2 (Function.update leastNonzeroLabel ![0, 0, 2] 0) = ∅ := by
  convert fullyLabelledCells_update_leastNonzeroLabel (n := 2) (N := 2) (i := 0) (by decide)
  decide

/-- For `N = 0` there is no Sperner labelling, in any dimension. -/
example (n : ℕ) : ¬ ∃ lab, IsSpernerLabelling n 0 lab :=
  mt exists_isSpernerLabelling_iff.1 (lt_irrefl 0)

end TauCeti.Examples.TopologicalCombinatorics
