/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed

/-!
# Lipschitz constants of two affine layers

The affine layer `x ↦ W x + b` is Lipschitz with constant the `ℓ²` operator norm `‖W‖₂` between
Euclidean spaces (`Matrix.l2_opNNNorm_le_iff_lipschitzWith_mulVec_add`), and with constant the
`ℓ∞` operator norm `‖W‖_∞`, the largest absolute row sum, between sup-normed spaces
(`Matrix.linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add`); in each case no smaller constant
works. For `C ≥ 0`, the bound `‖W‖₂² ≤ C` holds exactly when `C • 1 - Wᵀ W` is positive
semidefinite (`Matrix.l2_opNorm_sq_le_iff_posSemidef`). This file evaluates these constants for
two weight matrices, which separate the two norms and locate the semidefinite threshold exactly.

* `W = diag(3, 1)` has `‖W‖₂ = ‖W‖_∞ = 3`. The matrix `9 • 1 - Wᵀ W = diag(0, 8)` is positive
  semidefinite while `8 • 1 - Wᵀ W` is not, so `9` is the least `C` certified by the semidefinite
  condition.
* `W = [[1, 1]]`, the functional `x ↦ x₀ + x₁`, has `‖W‖₂ = √2` and `‖W‖_∞ = 2`, the `ℓ²` and the
  `ℓ¹` norm of its row. So `x ↦ W x + b` is `K`-Lipschitz on the Euclidean plane exactly when
  `√2 ≤ K`, and on the plane with the sup norm exactly when `2 ≤ K`.

## References

* C. Szegedy, W. Zaremba, I. Sutskever, J. Bruna, D. Erhan, I. Goodfellow and R. Fergus,
  *Intriguing properties of neural networks*, ICLR 2014, arXiv:1312.6199, §4.3, for the
  layerwise operator-norm bounds on Lipschitz constants.
-/

public section

open Matrix WithLp
open scoped NNReal

namespace TauCeti.Examples.AffineLayers

/-- The `1 × 2` weight matrix `[[1, 1]]` is the matrix with the single row `(1, 1)`. -/
private theorem row_eq_replicateRow : !![(1 : ℝ), 1] = replicateRow (Fin 1) ![1, 1] := by
  ext i j
  fin_cases i
  fin_cases j <;> rfl

section L2

open scoped Matrix.Norms.L2Operator

/-- **`‖diag(3, 1)‖₂ = 3`.** The `ℓ²` operator norm of a diagonal matrix is the largest absolute
value of its diagonal entries. -/
theorem l2_opNorm_diagonal_three_one : ‖(diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 3 := by
  rw [l2_opNorm_diagonal]
  simp [Pi.norm_def, Fin.univ_succ]

/-- The Gram matrix of `diag(3, 1)` is `diag(9, 1)`, so `9 • 1 - Wᵀ W = diag(0, 8)`. -/
private theorem nine_smul_one_sub_transpose_mul_self :
    (9 : ℝ) • 1 - (diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * diagonal ![3, 1] =
      diagonal ![0, 8] := by
  rw [diagonal_transpose, diagonal_mul_diagonal, smul_one_eq_diagonal, diagonal_sub]
  congr 1
  ext i
  fin_cases i <;> norm_num

/-- **The semidefinite condition at `C = 9`.** For `W = diag(3, 1)` the matrix
`9 • 1 - Wᵀ W = diag(0, 8)` is positive semidefinite, certifying `‖W‖₂ ≤ 3`. -/
example : ((9 : ℝ) • 1 - (diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
    diagonal ![3, 1]).PosSemidef := by
  rw [nine_smul_one_sub_transpose_mul_self]
  exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- **The semidefinite condition fails at `C = 8`.** For `W = diag(3, 1)` the matrix
`8 • 1 - Wᵀ W` is not positive semidefinite, since `‖W‖₂² = 9 > 8`. -/
example : ¬ ((8 : ℝ) • 1 - (diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
    diagonal ![3, 1]).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← l2_opNorm_sq_le_iff_posSemidef (by norm_num),
    l2_opNorm_diagonal_three_one]
  norm_num

/-- The affine layer `x ↦ diag(3, 1) x + b` on the Euclidean plane is `K`-Lipschitz exactly when
`3 ≤ K`. -/
example (b : Fin 2 → ℝ) {K : ℝ≥0} :
    LipschitzWith K (fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 ((diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ofLp x + b)) ↔ 3 ≤ K := by
  rw [← l2_opNNNorm_le_iff_lipschitzWith_mulVec_add, ← NNReal.coe_le_coe, coe_nnNorm,
    l2_opNorm_diagonal_three_one]
  norm_cast

/-- **`‖[[1, 1]]‖₂ = √2`.** The `ℓ²` operator norm of the functional `x ↦ x₀ + x₁` is the
Euclidean norm `√2` of its row. -/
theorem l2_opNorm_row_one_one : ‖!![(1 : ℝ), 1]‖ = √2 := by
  rw [row_eq_replicateRow, l2_opNorm_replicateRow, EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_two]

/-- The affine layer `x ↦ [[1, 1]] x + b` on the Euclidean plane is `K`-Lipschitz exactly when
`√2 ≤ K`. -/
example (b : Fin 1 → ℝ) {K : ℝ≥0} :
    LipschitzWith K (fun x : EuclideanSpace ℝ (Fin 2) ↦ toLp 2 (!![(1 : ℝ), 1] *ᵥ ofLp x + b)) ↔
      √2 ≤ K := by
  rw [← l2_opNNNorm_le_iff_lipschitzWith_mulVec_add, ← NNReal.coe_le_coe, coe_nnNorm,
    l2_opNorm_row_one_one]

end L2

section Linfty

open scoped Matrix.Norms.Operator

/-- **`‖[[1, 1]]‖_∞ = 2`.** The `ℓ∞` operator norm of the functional `x ↦ x₀ + x₁` is the `ℓ¹`
norm `2` of its row. -/
theorem linfty_opNorm_row_one_one : ‖!![(1 : ℝ), 1]‖ = 2 := by
  norm_num [linfty_opNorm_def, Fin.sum_univ_two]

/-- The affine layer `x ↦ [[1, 1]] x + b` on the plane with the sup norm is `K`-Lipschitz exactly
when `2 ≤ K`. -/
example (b : Fin 1 → ℝ) {K : ℝ≥0} :
    LipschitzWith K (fun x : Fin 2 → ℝ ↦ !![(1 : ℝ), 1] *ᵥ x + b) ↔ 2 ≤ K := by
  rw [← linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add, ← NNReal.coe_le_coe, coe_nnNorm,
    linfty_opNorm_row_one_one]
  norm_cast

/-- `‖diag(3, 1)‖_∞ = 3`: in the sup norm the diagonal layer is also exactly `3`-Lipschitz. -/
example : ‖(diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 3 := by
  rw [linfty_opNorm_diagonal]
  simp [Pi.norm_def, Fin.univ_succ]

end Linfty

end TauCeti.Examples.AffineLayers
