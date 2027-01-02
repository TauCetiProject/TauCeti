/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.OpUnitBall
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# Skew generator for the Stiefel manifold

The skew part of the product of a matrix field and the transpose of the current point
generates a tangent direction even when the point has lost orthogonality. Its Frobenius
norm is bounded by that of the field on the operator-norm unit ball.
For any skew-symmetric `W`, `Matrix.frobenius_real_inner_mul_of_transpose_eq_neg` expresses
the pairing of the field with `W * Y` as the pairing of the generator with `W`.
-/

public section

namespace Matrix

open TauCeti
open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The skew-symmetric part `(G Yᵀ - Y Gᵀ) / 2` of `G * Yᵀ`. -/
noncomputable def stiefelSkew (Y G : Matrix m n ℝ) : Matrix m m ℝ :=
  (skewAdjointPart ℝ (G * Yᵀ) : Matrix m m ℝ)

omit [Fintype m] in
/-- Formula for the skew generator. -/
theorem stiefelSkew_def (Y G : Matrix m n ℝ) :
    Y.stiefelSkew G = (1 / 2 : ℝ) • (G * Yᵀ - (G * Yᵀ)ᵀ) := by
  rw [stiefelSkew, skewAdjointPart_apply_coe, invOf_eq_inv, one_div,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

omit [Fintype m] in
/-- The generator is skew-symmetric even away from the Stiefel manifold. -/
@[simp]
theorem transpose_stiefelSkew (Y G : Matrix m n ℝ) :
    (Y.stiefelSkew G)ᵀ = -Y.stiefelSkew G := by
  simpa only [stiefelSkew, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (skewAdjoint.star_val_eq (x := skewAdjointPart ℝ (G * Yᵀ)))

/-- The skew generator gives a tangent direction at every matrix. -/
theorem transpose_mul_smul_stiefelSkew_mul_add_transpose_mul_eq_zero (Y G : Matrix m n ℝ) (a : ℝ) :
    Yᵀ * (a • (Y.stiefelSkew G * Y)) + (a • (Y.stiefelSkew G * Y))ᵀ * Y = 0 := by
  rw [← Matrix.smul_mul]
  apply Y.transpose_mul_mul_add_transpose_mul_eq_zero_of_transpose_eq_neg
  simp

/-- Pairing `G` with `W * Y` for skew-symmetric `W` only sees the skew part of `G * Yᵀ`. -/
theorem frobenius_real_inner_mul_of_transpose_eq_neg (Y G : Matrix m n ℝ)
    {W : Matrix m m ℝ} (hW : Wᵀ = -W) :
    ⟪G, W * Y⟫_ℝ = ⟪Y.stiefelSkew G, W⟫_ℝ := by
  have h := frobenius_inner_conjTranspose_right (G * Yᵀ) W
  simp only [conjTranspose_eq_transpose_of_trivial, conj_trivial, hW, inner_neg_right] at h
  rw [← frobenius_inner_mul_conjTranspose_left, conjTranspose_eq_transpose_of_trivial,
    stiefelSkew_def, real_inner_smul_left, inner_sub_left, ← h]
  ring

/-- The linear term along the skew direction is the squared norm of its generator. -/
theorem frobenius_real_inner_stiefelSkew_mul (Y G : Matrix m n ℝ) :
    ⟪G, Y.stiefelSkew G * Y⟫_ℝ = ‖Y.stiefelSkew G‖ ^ 2 := by
  rw [frobenius_real_inner_mul_of_transpose_eq_neg Y G (transpose_stiefelSkew Y G),
    real_inner_self_eq_norm_sq]

variable [DecidableEq n] {Y : Matrix m n ℝ}

/-- The skew generator on the operator-norm unit ball is bounded by the gradient. -/
theorem frobenius_norm_stiefelSkew_le (hY : Y ∈ opUnitBall m n) (G : Matrix m n ℝ) :
    ‖Y.stiefelSkew G‖ ≤ ‖G‖ := by
  have h : ‖Y.stiefelSkew G‖ ^ 2 ≤ ‖G‖ * ‖Y.stiefelSkew G‖ := by
    rw [← frobenius_real_inner_stiefelSkew_mul]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (frobenius_norm_mul_le_of_mem_opUnitBall_right hY _) (norm_nonneg _))
  nlinarith [norm_nonneg G]

end Matrix
