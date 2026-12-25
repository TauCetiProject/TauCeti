/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Rado.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Ramsey.Rado.Sufficiency

/-!
# Rado's theorem for one equation

A single equation `∑ i, a i x i = 0` with nonzero rational coefficients, in at least one variable,
is partition regular exactly when some nonempty set of the coefficients sums to `0` (Rado). For
one row with nonzero entries the columns condition says exactly this: the least block sums to `0`,
and conversely a zero-sum set `I` and its complement form two blocks, since a nonzero column of
`I` spans `ℚ`.

## Main results

* `Matrix.columnsCondition_single_iff`: the columns condition for one row.
* `Matrix.isPartitionRegular_single_iff`: **Rado's theorem for one equation**.
* Checks: `Matrix.not_isPartitionRegular_zero_one`, `Matrix.isPartitionRegular_one_lambda_neg_one`
  and `Matrix.not_isPartitionRegular_two_three_neg_six`.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, pp. 29–31.
-/

public section

open Finset

namespace Matrix

variable {κ : Type*} [Fintype κ]

/-- The columns condition for one row with nonzero entries: some nonempty set of the entries sums
to `0`. -/
theorem columnsCondition_single_iff [Nonempty κ] (a : κ → ℚ) (ha : ∀ i, a i ≠ 0) :
    (of fun (_ : Fin 1) i ↦ a i).ColumnsCondition ↔
      ∃ I : Finset κ, I.Nonempty ∧ ∑ i ∈ I, a i = 0 := by
  classical
  have hcol (i : κ) : (of fun (_ : Fin 1) i ↦ a i).col i = fun _ ↦ a i := rfl
  constructor
  · -- The least block that occurs has no earlier columns, so its entries sum to `0`.
    intro h
    obtain ⟨t, b, hb⟩ := columnsCondition_iff.1 h
    obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ b univ_nonempty
    have h0 := sum_col_eq_zero_of_forall_le (hb (b i₀)) fun i ↦ hi₀ i (mem_univ i)
    refine ⟨univ.filter fun i ↦ b i = b i₀, ⟨i₀, by simp⟩, ?_⟩
    simpa [hcol, Finset.sum_apply] using congrFun h0 0
  · -- Blocks `I` and its complement; the column of `j ∈ I` spans `ℚ`.
    rintro ⟨I, ⟨j, hj⟩, hI⟩
    refine columnsCondition_iff.2 ⟨2, fun i ↦ if i ∈ I then 0 else 1, fun s ↦ ?_⟩
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · convert (Submodule.span ℚ _).zero_mem
      ext k
      simpa [hcol, Finset.sum_apply] using hI
    · have hmem : (of fun (_ : Fin 1) i ↦ a i).col j ∈ Submodule.span ℚ
          ((of fun (_ : Fin 1) i ↦ a i).col '' {i | (if i ∈ I then 0 else 1 : Fin 2) < 1}) :=
        Submodule.subset_span ⟨j, by simp [hj], rfl⟩
      have hsum : ∑ i with (if i ∈ I then 0 else 1 : Fin 2) = 1,
          (of fun (_ : Fin 1) i ↦ a i).col i =
            ((∑ i ∈ Iᶜ, a i) / a j) • (of fun (_ : Fin 1) i ↦ a i).col j := by
        ext k
        simp [hcol, Finset.sum_apply, ha j, filter_not, compl_eq_univ_sdiff]
      rw [hsum]
      exact Submodule.smul_mem _ _ hmem

/-- **Rado's theorem for one equation**: for nonempty `κ` and nonzero coefficients `a`, the equation
`∑ i, a i x i = 0` is partition regular exactly when some nonempty set of the coefficients sums
to `0`. With no variables the equation is partition regular (`isPartitionRegular_of_isEmpty`), but
there is no nonempty set of coefficients. -/
theorem isPartitionRegular_single_iff [Nonempty κ] (a : κ → ℚ) (ha : ∀ i, a i ≠ 0) :
    (of fun (_ : Fin 1) i ↦ a i).IsPartitionRegular ↔
      ∃ I : Finset κ, I.Nonempty ∧ ∑ i ∈ I, a i = 0 := by
  rw [isPartitionRegular_iff_columnsCondition, columnsCondition_single_iff a ha]

/-- Check: the nonzero hypothesis of `isPartitionRegular_single_iff` is needed. The coefficients
`(0, 1)` have the zero-sum set `{0}`, but `0 x₀ + x₁ = 0` has no positive solution. -/
theorem not_isPartitionRegular_zero_one :
    ¬ (of fun (_ : Fin 1) i ↦ ![(0 : ℚ), 1] i).IsPartitionRegular := by
  intro h
  obtain ⟨x, hx, hAx, -⟩ := isPartitionRegular_iff.1 h 1 fun _ ↦ 0
  have h1 : (x 1 : ℚ) = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAx 0
  exact (hx 1).ne' (by exact_mod_cast h1)

/-- Check: `x + λ y - z = 0` is partition regular for every `λ`. For `λ ≠ 0` the zero-sum set is
`{0, 2}`; for `λ = 0` the constant `1` is a solution. -/
theorem isPartitionRegular_one_lambda_neg_one (l : ℚ) :
    (of fun (_ : Fin 1) i ↦ ![1, l, -1] i).IsPartitionRegular := by
  rcases eq_or_ne l 0 with rfl | hl
  · refine isPartitionRegular_iff.2 fun r χ ↦ ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_, fun _ _ ↦ rfl⟩
    ext j
    simp [mulVec, dotProduct, Fin.sum_univ_three]
  · exact (isPartitionRegular_single_iff _ fun i ↦ by fin_cases i <;> simp [hl]).2
      ⟨{0, 2}, by simp, by simp⟩

/-- Check: `2 x + 3 y - 6 z = 0` is not partition regular, since no nonempty subset of
`{2, 3, -6}` sums to `0`. -/
theorem not_isPartitionRegular_two_three_neg_six :
    ¬ (of fun (_ : Fin 1) i ↦ ![(2 : ℚ), 3, -6] i).IsPartitionRegular := by
  rw [isPartitionRegular_single_iff _ fun i ↦ by fin_cases i <;> norm_num]
  rintro ⟨I, hI, hs⟩
  have key : ∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (![2, 3, -6] i : ℤ) ≠ 0 := by decide
  have hcast (i : Fin 3) : ((![2, 3, -6] i : ℤ) : ℚ) = ![(2 : ℚ), 3, -6] i := by
    fin_cases i <;> norm_num
  refine key I hI ?_
  rw [← Int.cast_inj (α := ℚ), Int.cast_sum, Int.cast_zero]
  simpa only [hcast] using hs

end Matrix
