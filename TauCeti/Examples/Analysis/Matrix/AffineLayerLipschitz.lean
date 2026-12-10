/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Normed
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

We compute these constants for two explicit weight matrices. For `W = diag(3, 1)`, both operator
norms are `3`, so `9 • 1 - Wᵀ W = diag(0, 8)` is positive semidefinite and `8 • 1 - Wᵀ W` is not.
For the row `W = [[1, 1]]`, the `ℓ²` operator norm is `√2`, the Euclidean norm of the row
(`Matrix.l2_opNorm_replicateRow`), while the `L∞` operator norm is `2`, the sum of the absolute
values of the row. Since no smaller constant works, the affine layer `x ↦ W x + b` is
`K`-Lipschitz exactly when `K` is at least the corresponding norm, for every bias `b`.

## References

* C. Szegedy, W. Zaremba, I. Sutskever, J. Bruna, D. Erhan, I. Goodfellow and R. Fergus,
  *Intriguing properties of neural networks*, ICLR 2014, arXiv:1312.6199, §4.3, for the
  layerwise operator-norm bounds on Lipschitz constants.
-/

public section

namespace TauCeti.AffineLayerLipschitzExample

open Matrix WithLp
open scoped NNReal

/-- The `1 × 2` weight matrix `[[1, 1]]` is the matrix with the single row `(1, 1)`. -/
private theorem row_one_one_eq_replicateRow : !![(1 : ℝ), 1] = replicateRow (Fin 1) ![1, 1] := by
  ext i j
  fin_cases j <;> simp

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- `W = diag(3, 1)` has `ℓ²` operator norm `3`, the largest absolute value of its diagonal
entries. -/
theorem l2_opNorm_diagonal_three_one : ‖diagonal ![(3 : ℝ), 1]‖ = 3 := by
  rw [l2_opNorm_diagonal]
  simp [Pi.norm_def, Fin.univ_succ]

/-- `W = diag(3, 1)` has `ℓ²` operator norm `3`. So `9 • 1 - Wᵀ W` is positive semidefinite,
and `8 • 1 - Wᵀ W` is not. -/
example : ‖diagonal ![(3 : ℝ), 1]‖ = 3 ∧
    ((9 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1]).PosSemidef ∧
    ¬ ((8 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1]).PosSemidef := by
  simp only [← conjTranspose_eq_transpose_of_trivial,
    ← l2_opNorm_sq_le_iff_posSemidef (by norm_num : (0 : ℝ) ≤ 9),
    ← l2_opNorm_sq_le_iff_posSemidef (by norm_num : (0 : ℝ) ≤ 8), l2_opNorm_diagonal_three_one]
  norm_num

/-- For `W = diag(3, 1)`, the certificate matrix `9 • 1 - Wᵀ W` is `diag(0, 8)`. -/
example : (9 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1] = diagonal ![0, 8] := by
  norm_num [smul_one_eq_diagonal]

/-- The affine layer `x ↦ diag(3, 1) x + b` on the Euclidean plane is `K`-Lipschitz exactly when
`3 ≤ K`. -/
example (b : Fin 2 → ℝ) {K : ℝ≥0} :
    LipschitzWith K (fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 (diagonal ![(3 : ℝ), 1] *ᵥ ofLp x + b)) ↔ 3 ≤ K := by
  rw [← l2_opNNNorm_le_iff_lipschitzWith_mulVec_add]
  simp only [← NNReal.coe_le_coe, coe_nnNorm, l2_opNorm_diagonal_three_one, NNReal.coe_ofNat]

/-- `W = [[1, 1]]` has `ℓ²` operator norm `√2`, the Euclidean norm of its row. -/
theorem l2_opNorm_row_one_one : ‖!![(1 : ℝ), 1]‖ = √2 := by
  rw [row_one_one_eq_replicateRow, l2_opNorm_replicateRow, EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_two]

/-- The affine layer `x ↦ [[1, 1]] x + b` on the Euclidean plane is `K`-Lipschitz exactly when
`√2 ≤ K`. -/
example (b : Fin 1 → ℝ) {K : ℝ≥0} :
    LipschitzWith K (fun x : EuclideanSpace ℝ (Fin 2) ↦ toLp 2 (!![(1 : ℝ), 1] *ᵥ ofLp x + b)) ↔
      √2 ≤ K := by
  rw [← l2_opNNNorm_le_iff_lipschitzWith_mulVec_add]
  simp only [← NNReal.coe_le_coe, coe_nnNorm, l2_opNorm_row_one_one]

end L2Operator

section LinftyOperator

open scoped Matrix.Norms.Operator

/-- `W = [[1, 1]]` has `L∞` operator norm `2`, the sum of the absolute values of its row. -/
theorem linfty_opNorm_row_one_one : ‖!![(1 : ℝ), 1]‖ = 2 := by
  norm_num [linfty_opNorm_def, Fin.sum_univ_two, one_add_one_eq_two]

/-- The affine layer `x ↦ [[1, 1]] x + b` on the plane with the maximum norm is `K`-Lipschitz
exactly when `2 ≤ K`. -/
example (b : Fin 1 → ℝ) {K : ℝ≥0} :
    LipschitzWith K (fun x : Fin 2 → ℝ ↦ !![(1 : ℝ), 1] *ᵥ x + b) ↔ 2 ≤ K := by
  rw [← linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add]
  simp only [← NNReal.coe_le_coe, coe_nnNorm, linfty_opNorm_row_one_one, NNReal.coe_ofNat]

/-- `W = diag(3, 1)` also has `L∞` operator norm `3`. -/
example : ‖diagonal ![(3 : ℝ), 1]‖ = 3 := by
  rw [linfty_opNorm_diagonal]
  simp [Pi.norm_def, Fin.univ_succ]

end LinftyOperator

end TauCeti.AffineLayerLipschitzExample
