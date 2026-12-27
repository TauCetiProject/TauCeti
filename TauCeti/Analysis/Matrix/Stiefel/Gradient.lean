/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Frobenius.Projection

/-!
# The Riemannian gradient on the Stiefel manifold and the skew stationarity measure

Let `X` be a real `m × n` matrix with orthonormal columns, `Xᵀ * X = 1`, and let `G` be any
matrix of the same shape, typically the Euclidean gradient of a cost at `X`. The Riemannian
gradient of the cost on the Stiefel manifold, for the metric induced by the Frobenius inner
product, is `G - X * sym (Xᵀ * G)` with `sym M = (M + Mᵀ) / 2`. Methods that avoid the polar
factor or the projection, such as gradient descent with one Newton–Schulz step per iteration,
measure stationarity instead by the skew-symmetric `m × m` matrix `skew (G * Xᵀ)`, with
`skew M = (M - Mᵀ) / 2`.

This file compares the two. Writing `G = X * (Xᵀ * G) + C`, so that `C = G - X * (Xᵀ * G)` is
the component of `G` orthogonal to the column space of `X`, both squared Frobenius norms are
computed exactly:

* `‖G - X * sym (Xᵀ * G)‖² = ‖skew (Xᵀ * G)‖² + ‖C‖²`;
* `‖skew (G * Xᵀ)‖² = ‖skew (Xᵀ * G)‖² + ‖C‖² / 2`.

Hence `‖grad‖² / 2 ≤ ‖skew (G * Xᵀ)‖² ≤ ‖grad‖²`, and the two norms agree when moreover
`C = 0`, that is when `G` lies in the column space of `X`, as always for square orthogonal `X`.
A bound on the skew measure along an iteration therefore bounds the Riemannian gradient at
points of the manifold, up to a factor `√2`.

Symmetric and skew-symmetric parts are written out as `(1 / 2 : ℝ) • (M + Mᵀ)` and
`(1 / 2 : ℝ) • (M - Mᵀ)`, the forms in which they occur in these iterations.

## Main results

* `Matrix.stiefelProj`: projection onto the Stiefel tangent space at an orthonormal frame.
* `Matrix.stiefelProj_add`, `Matrix.stiefelProj_smul`, `Matrix.stiefelProj_zero`: the formula
  is linear in the direction even when the columns of the base matrix are not orthonormal.
* `Matrix.frobenius_inner_stiefelProj_left`: projection preserves the pairing with tangent
  directions.
* `Matrix.stiefelProj_stiefelProj`: idempotence at points with orthonormal columns.
* `Matrix.frobenius_norm_sub_mul_sym_sq`: the exact formula for `‖grad‖²`.
* `Matrix.frobenius_norm_skew_mul_transpose_sq`: the exact formula for `‖skew (G * Xᵀ)‖²`.
* `Matrix.frobenius_norm_sub_mul_sym_sq_le` and `Matrix.frobenius_norm_skew_mul_transpose_sq_le`:
  the two-sided comparison.
* `Matrix.frobenius_norm_skew_mul_transpose_eq_of_mul_transpose_mul_eq`: equality when
  `X * (Xᵀ * G) = G`, for instance for square orthogonal `X`.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023, §7.3, equation (7.28) (the Riemannian gradient on the Stiefel manifold).
* Y. Su and W. Huang, *An inexact Riemannian gradient descent algorithm on the Stiefel manifold
  with one Newton–Schulz iteration*, arXiv:2608.22774 (the iteration driven by
  `skew (G * Xᵀ) * X`).
-/

public section

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

section Projection

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Orthogonal projection of `Y` onto the Stiefel tangent space at `X` when `Xᵀ X = 1`. -/
noncomputable def stiefelProj (X Y : Matrix m n ℝ) : Matrix m n ℝ :=
  Y - X * ((1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X))

/-- Formula for the tangent projection. -/
theorem stiefelProj_def (X Y : Matrix m n ℝ) :
    X.stiefelProj Y = Y - X * ((1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X)) := (rfl)

/-- The projection formula is additive in the direction for every base matrix. -/
theorem stiefelProj_add (X Y Z : Matrix m n ℝ) :
    X.stiefelProj (Y + Z) = X.stiefelProj Y + X.stiefelProj Z := by
  simp only [stiefelProj_def, Matrix.mul_add, transpose_add, Matrix.add_mul, smul_add]
  abel

/-- Real scaling of a direction commutes with the projection formula. -/
theorem stiefelProj_smul (X : Matrix m n ℝ) (a : ℝ) (Y : Matrix m n ℝ) :
    X.stiefelProj (a • Y) = a • X.stiefelProj Y := by
  simp only [stiefelProj_def, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    smul_sub, smul_comm (1 / 2 : ℝ) a]

/-- The zero direction projects to zero at every base matrix. -/
@[simp]
theorem stiefelProj_zero (X : Matrix m n ℝ) : X.stiefelProj 0 = 0 := by
  simp [stiefelProj_def]

/-- The tangency equation alone makes the projection fix a direction. -/
theorem stiefelProj_eq_self_of_tangent {X Y : Matrix m n ℝ}
    (hY : Xᵀ * Y + Yᵀ * X = 0) : X.stiefelProj Y = Y := by
  simp [stiefelProj_def, hY]

omit [Fintype n] in
private theorem isSymm_stiefelCorrection (X Y : Matrix m n ℝ) :
    ((1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X)).IsSymm := by
  simpa only [transpose_mul, transpose_transpose] using
    (isSymm_add_transpose_self (Xᵀ * Y)).smul (1 / 2 : ℝ)

/-- The projection preserves the Frobenius pairing with every tangent direction, even
without assuming that the base matrix has orthonormal columns. -/
theorem frobenius_inner_stiefelProj_left (X Y : Matrix m n ℝ) {Z : Matrix m n ℝ}
    (hZ : Xᵀ * Z + Zᵀ * X = 0) : ⟪X.stiefelProj Y, Z⟫_ℝ = ⟪Y, Z⟫_ℝ := by
  let S := (1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X)
  have hS : S.IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_stiefelCorrection X Y)
  have hskew : (Xᴴ * Z)ᴴ = -(Xᴴ * Z) := by
    rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose]
    exact eq_neg_of_add_eq_zero_right hZ
  have hz : ⟪X * S, Z⟫_ℝ = 0 := by
    rw [real_inner_comm, ← frobenius_inner_conjTranspose_mul_left, real_inner_comm]
    exact hS.frobenius_real_inner_eq_zero_of_conjTranspose_eq_neg hskew
  rw [stiefelProj_def, inner_sub_left, hz, sub_zero]

/-- Projected directions satisfy the Stiefel tangency equation. -/
theorem transpose_mul_stiefelProj_add [DecidableEq n] {X : Matrix m n ℝ} (hX : Xᵀ * X = 1)
    (Y : Matrix m n ℝ) : Xᵀ * X.stiefelProj Y + (X.stiefelProj Y)ᵀ * X = 0 := by
  let S := (1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X)
  have hS : S.IsSymm := isSymm_stiefelCorrection X Y
  have h : Xᵀ * X.stiefelProj Y = Xᵀ * Y - S := by
    rw [stiefelProj_def, Matrix.mul_sub, ← Matrix.mul_assoc, hX, one_mul]
  have ht := congrArg Matrix.transpose h
  simp only [transpose_mul, transpose_sub, transpose_transpose, hS.eq] at ht
  rw [h, ht, sub_add_sub_comm]
  dsimp only [S]
  rw [← add_smul]
  norm_num

/-- At a matrix with orthonormal columns the tangent projection is idempotent. -/
@[simp]
theorem stiefelProj_stiefelProj [DecidableEq n] {X : Matrix m n ℝ}
    (hX : Xᵀ * X = 1) (Y : Matrix m n ℝ) :
    X.stiefelProj (X.stiefelProj Y) = X.stiefelProj Y :=
  stiefelProj_eq_self_of_tangent (transpose_mul_stiefelProj_add hX Y)

/-- The scaled projected gradient is a tangent step. -/
theorem transpose_mul_smul_stiefelProj_add [DecidableEq n] {X : Matrix m n ℝ} (hX : Xᵀ * X = 1)
    (a : ℝ) (Y : Matrix m n ℝ) :
    Xᵀ * (a • X.stiefelProj Y) + (a • X.stiefelProj Y)ᵀ * X = 0 := by
  rw [← stiefelProj_smul, transpose_mul_stiefelProj_add hX]

end Projection

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {X : Matrix m n ℝ}
  (G : Matrix m n ℝ)

/-- The gradient expansion: `‖G - X S‖² = ‖G‖² - ‖S‖²` for `S = sym (Xᵀ * G)`, since
`⟪G, X S⟫ = ⟪Xᵀ * G, S⟫ = ‖S‖²`. -/
private theorem frobenius_norm_sub_mul_sym_sq_eq_sub (hX : Xᵀ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ ^ 2 =
      ‖G‖ ^ 2 - ‖(1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)‖ ^ 2 := by
  have hMt : (Xᵀ * G)ᵀ = Gᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hXc : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  have hS := frobenius_norm_half_smul_add_conjTranspose_sq (Xᵀ * G)
  rw [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] at hS
  rw [norm_sub_sq_real, frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hXc,
    ← frobenius_inner_conjTranspose_mul_left, conjTranspose_eq_transpose_of_trivial, ← hMt,
    real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hS]
  ring

/-- **The Riemannian gradient on the Stiefel manifold.** For `Xᵀ * X = 1`, the squared Frobenius
norm of `G - X * sym (Xᵀ * G)` is the squared norm of `skew (Xᵀ * G)` plus that of the normal
component `G - X * (Xᵀ * G)`. -/
theorem frobenius_norm_sub_mul_sym_sq (hX : Xᵀ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ ^ 2 =
      ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖ ^ 2 + ‖G - X * (Xᵀ * G)‖ ^ 2 := by
  have hMt : (Xᵀ * G)ᴴ = Gᵀ * X := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  have hXc : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  have hS := frobenius_norm_half_smul_add_conjTranspose_sq (Xᵀ * G)
  have hK := frobenius_norm_half_smul_sub_conjTranspose_sq (Xᵀ * G)
  have hP := frobenius_norm_sq_eq_add_of_conjTranspose_mul_self_eq_one hXc G
  rw [hMt] at hS hK
  rw [conjTranspose_eq_transpose_of_trivial] at hP
  linarith [frobenius_norm_sub_mul_sym_sq_eq_sub G hX]

/-- **The skew stationarity measure.** For `Xᵀ * X = 1`, the squared Frobenius norm of
`skew (G * Xᵀ)` is the squared norm of `skew (Xᵀ * G)` plus half that of the normal component
`G - X * (Xᵀ * G)`. -/
theorem frobenius_norm_skew_mul_transpose_sq (hX : Xᵀ * X = 1) :
    ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ ^ 2 =
      ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖ ^ 2 + ‖G - X * (Xᵀ * G)‖ ^ 2 / 2 := by
  have hMt : (Xᵀ * G)ᵀ = Gᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hXc : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  have hN : ‖G * Xᵀ‖ = ‖G‖ := frobenius_norm_mul_of_mul_conjTranspose_self_eq_one
    (by rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose]) G
  have hI := frobenius_inner_self_conjTranspose_mul_comm G X
  have hL := frobenius_norm_half_smul_sub_conjTranspose_sq (G * Xᵀ)
  have hK := frobenius_norm_half_smul_sub_conjTranspose_sq (Xᵀ * G)
  have hP := frobenius_norm_sq_eq_add_of_conjTranspose_mul_self_eq_one hXc G
  simp only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] at hI hL hK hP
  rw [hI, hMt, hN] at hL
  rw [hMt] at hK
  rw [hL]
  linarith

/-- For `Xᵀ * X = 1`, half the squared Frobenius norm of the Riemannian gradient
`G - X * sym (Xᵀ * G)` is at most the squared norm of `skew (G * Xᵀ)`. Equality holds when
`Xᵀ * G` is symmetric. -/
theorem frobenius_norm_sub_mul_sym_sq_le (hX : Xᵀ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ ^ 2 / 2 ≤
      ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ ^ 2 := by
  rw [frobenius_norm_sub_mul_sym_sq G hX, frobenius_norm_skew_mul_transpose_sq G hX]
  linarith [sq_nonneg ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖]

/-- For `Xᵀ * X = 1`, the squared Frobenius norm of `skew (G * Xᵀ)` is at most that of the
Riemannian gradient `G - X * sym (Xᵀ * G)`. Equality holds when `G` lies in the column space
of `X`. -/
theorem frobenius_norm_skew_mul_transpose_sq_le (hX : Xᵀ * X = 1) :
    ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ ^ 2 ≤
      ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ ^ 2 := by
  rw [frobenius_norm_sub_mul_sym_sq G hX, frobenius_norm_skew_mul_transpose_sq G hX]
  linarith [sq_nonneg ‖G - X * (Xᵀ * G)‖]

/-- For `Xᵀ * X = 1` and `G` in the column space of `X`, that is `X * (Xᵀ * G) = G` (for
instance when `X * Xᵀ = 1`, as for square orthogonal `X`), the skew stationarity measure
`skew (G * Xᵀ)` and the Riemannian gradient `G - X * sym (Xᵀ * G)` have the same Frobenius
norm. -/
theorem frobenius_norm_skew_mul_transpose_eq_of_mul_transpose_mul_eq (hX : Xᵀ * X = 1)
    (hG : X * (Xᵀ * G) = G) :
    ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ =
      ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sub_mul_sym_sq G hX,
    frobenius_norm_skew_mul_transpose_sq G hX, hG, sub_self, norm_zero]
  ring

end Matrix
