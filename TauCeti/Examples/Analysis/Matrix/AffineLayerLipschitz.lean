/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Lipschitz constants of small affine layers

The least Lipschitz constant of an affine layer `x ↦ W x + b` is the operator norm of `W`: the
`ℓ²` operator norm between Euclidean spaces (`Matrix.l2_opNNNorm_le_iff_lipschitzWith_mulVec_add`)
and the `L∞` operator norm, the largest absolute row sum, for the maximum norm
(`Matrix.linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add`). For `λ ≥ 0`, the bound
`‖W‖₂ ^ 2 ≤ λ` is the positive semidefiniteness of `λ • 1 - Wᵀ W`
(`Matrix.l2_opNorm_sq_le_iff_posSemidef`).

We compute these constants for two explicit weight matrices. For `W = diag(3, 1)`, the `ℓ²`
operator norm is `3`, so `9 • 1 - Wᵀ W = diag(0, 8)` is positive semidefinite and
`8 • 1 - Wᵀ W` is not. For the row `W = [[1, 1]]`, the `ℓ²` operator norm is `√2`, by
Cauchy–Schwarz with equality at `(1, 1)`, while the `L∞` operator norm is `2`.
-/

public section

namespace TauCeti.AffineLayerLipschitzExample

open Matrix

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- `W = diag(3, 1)` has `ℓ²` operator norm `3`. So `9 • 1 - Wᵀ W` is positive semidefinite,
and `8 • 1 - Wᵀ W` is not. -/
example : ‖diagonal ![(3 : ℝ), 1]‖ = 3 ∧
    ((9 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1]).PosSemidef ∧
    ¬ ((8 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1]).PosSemidef := by
  have h : ‖diagonal ![(3 : ℝ), 1]‖ = 3 := by
    rw [l2_opNorm_diagonal]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(3 : ℝ), 1] 0
  simp only [← conjTranspose_eq_transpose_of_trivial,
    ← l2_opNorm_sq_le_iff_posSemidef (by norm_num : (0 : ℝ) ≤ 9),
    ← l2_opNorm_sq_le_iff_posSemidef (by norm_num : (0 : ℝ) ≤ 8), h]
  norm_num

/-- For `W = diag(3, 1)`, the certificate matrix `9 • 1 - Wᵀ W` is `diag(0, 8)`. -/
example : (9 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1] = diagonal ![0, 8] := by
  rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_sub]
  congr 1
  ext i
  fin_cases i <;> norm_num

/-- `W = [[1, 1]]` has `ℓ²` operator norm `√2`: the bound `‖W x‖² ≤ 2 ‖x‖²` is Cauchy–Schwarz,
with equality at `x = (1, 1)`. -/
example : ‖!![(1 : ℝ), 1]‖ = √2 := by
  have h2 : ‖!![(1 : ℝ), 1]‖ ^ 2 = 2 := by
    apply le_antisymm
    · refine (l2_opNorm_sq_le_iff zero_le_two).2 fun a ↦ ?_
      simpa [Fin.sum_univ_two, mulVec, dotProduct, Real.norm_eq_abs, sq_abs, one_add_one_eq_two]
        using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 2 ↦ (1 : ℝ)) a
    · have h := sum_norm_sq_mulVec_le !![(1 : ℝ), 1] ![1, 1]
      have hl : ∑ i, ‖(!![(1 : ℝ), 1] *ᵥ ![1, 1]) i‖ ^ 2 = 4 := by
        norm_num [Fin.sum_univ_two, mulVec, dotProduct]
      have hr : ∑ j, ‖(![1, 1] : Fin 2 → ℝ) j‖ ^ 2 = 2 := by
        norm_num [Fin.sum_univ_two]
      rw [hl, hr] at h
      linarith
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

end L2Operator

section LinftyOperator

open scoped Matrix.Norms.Operator

/-- `W = [[1, 1]]` has `L∞` operator norm `2`, the sum of the absolute values of its row. -/
example : ‖!![(1 : ℝ), 1]‖ = 2 := by
  norm_num [linfty_opNorm_def, Fin.sum_univ_two, one_add_one_eq_two]

end LinftyOperator

end TauCeti.AffineLayerLipschitzExample
