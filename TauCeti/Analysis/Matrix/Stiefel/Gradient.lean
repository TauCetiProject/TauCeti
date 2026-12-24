/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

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

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {X : Matrix m n ℝ}
  (G : Matrix m n ℝ)

/-- The squared Frobenius norm of the symmetric part of a square real matrix. -/
private theorem frobenius_norm_half_smul_add_transpose_sq {k : Type*} [Fintype k]
    (A : Matrix k k ℝ) : ‖(1 / 2 : ℝ) • (A + Aᵀ)‖ ^ 2 = (‖A‖ ^ 2 + ⟪A, Aᵀ⟫) / 2 := by
  rw [norm_smul, mul_pow, norm_add_sq_real, frobenius_norm_transpose, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- The squared Frobenius norm of the skew-symmetric part of a square real matrix. -/
private theorem frobenius_norm_half_smul_sub_transpose_sq {k : Type*} [Fintype k]
    (A : Matrix k k ℝ) : ‖(1 / 2 : ℝ) • (A - Aᵀ)‖ ^ 2 = (‖A‖ ^ 2 - ⟪A, Aᵀ⟫) / 2 := by
  rw [norm_smul, mul_pow, norm_sub_sq_real, frobenius_norm_transpose, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- The gradient expansion: `‖G - X S‖² = ‖G‖² - ‖S‖²` for `S = sym (Xᵀ * G)`, since
`⟪G, X S⟫ = ⟪Xᵀ * G, S⟫ = ‖S‖²`. -/
private theorem frobenius_norm_sub_mul_sym_sq_eq_sub (hX : Xᵀ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ ^ 2 =
      ‖G‖ ^ 2 - ‖(1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)‖ ^ 2 := by
  have hMt : (Xᵀ * G)ᵀ = Gᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hXc : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  rw [norm_sub_sq_real, frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hXc,
    ← frobenius_inner_conjTranspose_mul_left, conjTranspose_eq_transpose_of_trivial, ← hMt,
    real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    frobenius_norm_half_smul_add_transpose_sq]
  ring

/-- Pythagoras for the normal component: `‖G‖² = ‖Xᵀ * G‖² + ‖G - X * (Xᵀ * G)‖²`. -/
private theorem frobenius_norm_sq_eq_add_normal (hX : Xᵀ * X = 1) :
    ‖G‖ ^ 2 = ‖Xᵀ * G‖ ^ 2 + ‖G - X * (Xᵀ * G)‖ ^ 2 := by
  have hXc : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  have h := (X.isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one
    hXc).frobenius_norm_sq_eq_add G
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
    frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hXc] at h

omit [DecidableEq n] in
/-- Moving `X` across the Frobenius inner product: `⟪G Xᵀ, (G Xᵀ)ᵀ⟫ = ⟪Xᵀ G, (Xᵀ G)ᵀ⟫`. -/
private theorem inner_mul_transpose_transpose_eq (X : Matrix m n ℝ) :
    ⟪G * Xᵀ, (G * Xᵀ)ᵀ⟫ = ⟪Xᵀ * G, (Xᵀ * G)ᵀ⟫ := by
  rw [transpose_mul, transpose_mul, transpose_transpose,
    ← conjTranspose_eq_transpose_of_trivial X, ← frobenius_inner_conjTranspose_mul_left,
    ← Matrix.mul_assoc, frobenius_inner_mul_conjTranspose_left]

/-- **The Riemannian gradient on the Stiefel manifold.** For `Xᵀ * X = 1`, the squared Frobenius
norm of `G - X * sym (Xᵀ * G)` is the squared norm of `skew (Xᵀ * G)` plus that of the normal
component `G - X * (Xᵀ * G)`. -/
theorem frobenius_norm_sub_mul_sym_sq (hX : Xᵀ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ ^ 2 =
      ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖ ^ 2 + ‖G - X * (Xᵀ * G)‖ ^ 2 := by
  have hMt : (Xᵀ * G)ᵀ = Gᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hS := frobenius_norm_half_smul_add_transpose_sq (Xᵀ * G)
  have hK := frobenius_norm_half_smul_sub_transpose_sq (Xᵀ * G)
  rw [hMt] at hS hK
  linarith [frobenius_norm_sub_mul_sym_sq_eq_sub G hX, frobenius_norm_sq_eq_add_normal G hX]

/-- **The skew stationarity measure.** For `Xᵀ * X = 1`, the squared Frobenius norm of
`skew (G * Xᵀ)` is the squared norm of `skew (Xᵀ * G)` plus half that of the normal component
`G - X * (Xᵀ * G)`. -/
theorem frobenius_norm_skew_mul_transpose_sq (hX : Xᵀ * X = 1) :
    ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ ^ 2 =
      ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖ ^ 2 + ‖G - X * (Xᵀ * G)‖ ^ 2 / 2 := by
  have hMt : (Xᵀ * G)ᵀ = Gᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hN : ‖G * Xᵀ‖ = ‖G‖ := frobenius_norm_mul_of_mul_conjTranspose_self_eq_one
    (by rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose]) G
  have hK := frobenius_norm_half_smul_sub_transpose_sq (Xᵀ * G)
  rw [hMt] at hK
  rw [frobenius_norm_half_smul_sub_transpose_sq, hN, inner_mul_transpose_transpose_eq, hMt]
  linarith [frobenius_norm_sq_eq_add_normal G hX]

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
