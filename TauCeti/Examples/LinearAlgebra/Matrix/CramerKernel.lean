/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Adjugate.CramerKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cramer bases of kernels: examples

For the row `[1 1 1]` (rank `1`, entries at most `M = 1`) and its `1 × 1` minor on the first
column, the Cramer kernel vectors of the other two columns are `(-1, 1, 0)` and `(-1, 0, 1)`,
with entries at most `1! · 1¹ = 1`.

For the row `[2 3]`, the Cramer kernel vector of the second column with respect to the first is
`(-3, 2)`, and no nonzero integer vector of the kernel has entries of absolute value at most `1`.
So the bound `r! Mʳ` of `Matrix.exists_int_basis_ker` cannot be replaced by `r!` alone.
-/

public section

open Matrix

namespace TauCeti.CramerKernelExamples

/-- The first column of a matrix with three columns, as a `1 × 1` column selection. -/
abbrev firstOfThree : Fin 1 ↪ Fin 3 := Fin.castLEEmb (by norm_num)

/-- The first column of a matrix with two columns, as a `1 × 1` column selection. -/
abbrev firstOfTwo : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by norm_num)

/-- Every column but the first lies outside the first-column selection. -/
private theorem notMem_range_castLEEmb {n : ℕ} (h : 1 ≤ n) {k : Fin n} (hk : 1 ≤ (k : ℕ)) :
    k ∉ Set.range (Fin.castLEEmb h) := by
  rintro ⟨a, rfl⟩
  simp at hk

/-- The Cramer kernel vector of the second column of `[1 1 1]` is `(-1, 1, 0)`. -/
theorem cramerKerVec_one_one_one_one :
    (!![(1 : ℤ), 1, 1]).cramerKerVec id firstOfThree 1 = ![-1, 1, 0] := by
  have h1 : (1 : Fin 3) ∉ Set.range firstOfThree := notMem_range_castLEEmb _ (by decide)
  have h0 : (!![(1 : ℤ), 1, 1]).cramerKerVec id firstOfThree 1 (firstOfThree 0) = -1 := by
    rw [cramerKerVec_apply_embedding _ _ _ h1]
    simp [cramer_subsingleton_apply]
  ext k
  fin_cases k
  · simpa using h0
  · simp [det_unique]
  · exact cramerKerVec_apply_of_ne _ _ _ _ (notMem_range_castLEEmb _ (by decide)) (by decide)

/-- The Cramer kernel vector of the third column of `[1 1 1]` is `(-1, 0, 1)`. -/
theorem cramerKerVec_one_one_one_two :
    (!![(1 : ℤ), 1, 1]).cramerKerVec id firstOfThree 2 = ![-1, 0, 1] := by
  have h2 : (2 : Fin 3) ∉ Set.range firstOfThree := notMem_range_castLEEmb _ (by decide)
  have h0 : (!![(1 : ℤ), 1, 1]).cramerKerVec id firstOfThree 2 (firstOfThree 0) = -1 := by
    rw [cramerKerVec_apply_embedding _ _ _ h2]
    simp [cramer_subsingleton_apply]
  ext k
  fin_cases k
  · simpa using h0
  · exact cramerKerVec_apply_of_ne _ _ _ _ (notMem_range_castLEEmb _ (by decide)) (by decide)
  · simp [det_unique]

/-- The Cramer kernel vector of the second column of `[2 3]` is `(-3, 2)`. -/
theorem cramerKerVec_two_three :
    (!![(2 : ℤ), 3]).cramerKerVec id firstOfTwo 1 = ![-3, 2] := by
  have h1 : (1 : Fin 2) ∉ Set.range firstOfTwo := notMem_range_castLEEmb _ (by decide)
  have h0 : (!![(2 : ℤ), 3]).cramerKerVec id firstOfTwo 1 (firstOfTwo 0) = -3 := by
    rw [cramerKerVec_apply_embedding _ _ _ h1]
    simp [cramer_subsingleton_apply]
  ext k
  fin_cases k
  · simpa using h0
  · simp [det_unique]

/-- The kernel of `[2 3]` contains no nonzero integer vector with entries of absolute value at
most `1`: the bound `r! Mʳ` cannot be replaced by `r!`. -/
theorem eq_zero_of_mulVec_two_three_eq_zero {v : Fin 2 → ℤ} (hv : !![(2 : ℤ), 3] *ᵥ v = 0)
    (hle : ∀ i, |v i| ≤ 1) : v = 0 := by
  have h : 2 * v 0 + 3 * v 1 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hv 0
  have := abs_le.mp (hle 0)
  have := abs_le.mp (hle 1)
  -- Then `3 v₁ = -2 v₀` is even, so `v₁ = 0`, and then `v₀ = 0`.
  have hv1 : v 1 = 0 := by omega
  have hv0 : v 0 = 0 := by omega
  ext i
  fin_cases i <;> simp [hv0, hv1]

end TauCeti.CramerKernelExamples
