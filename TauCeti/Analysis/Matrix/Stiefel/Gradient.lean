/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Frobenius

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
`X * Xᵀ = 1`, as for square `X` (then `C = 0`). A bound on the skew measure along an iteration
therefore bounds the Riemannian gradient at points of the manifold, up to a factor `√2`.

Symmetric and skew-symmetric parts are written out as `(1 / 2 : ℝ) • (M + Mᵀ)` and
`(1 / 2 : ℝ) • (M - Mᵀ)`, the forms in which they occur in these iterations.

## Main results

* `Matrix.frobenius_norm_sub_mul_sym_sq`: the exact formula for `‖grad‖²`.
* `Matrix.frobenius_norm_skew_mul_transpose_sq`: the exact formula for `‖skew (G * Xᵀ)‖²`.
* `Matrix.frobenius_norm_sub_mul_sym_sq_le` and `Matrix.frobenius_norm_skew_mul_transpose_sq_le`:
  the two-sided comparison.
* `Matrix.frobenius_norm_skew_mul_transpose_eq_of_mul_transpose_self_eq_one`: equality for
  square orthogonal `X`.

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

/-- The three scalar relations behind the comparison, with `M = Xᵀ * G` and `S`, `K` its
symmetric and skew-symmetric parts: `‖G - X S‖² = ‖G‖² - ‖S‖²`,
`‖G‖² = ‖S‖² + ‖K‖² + ‖G - X M‖²` and `2 ‖skew (G Xᵀ)‖² = ‖G‖² - ‖S‖² + ‖K‖²`. -/
private theorem frobenius_norm_sq_relations (hX : Xᵀ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ ^ 2 =
        ‖G‖ ^ 2 - ‖(1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)‖ ^ 2 ∧
      ‖G‖ ^ 2 = ‖(1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)‖ ^ 2 +
        ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖ ^ 2 + ‖G - X * (Xᵀ * G)‖ ^ 2 ∧
      2 * ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ ^ 2 =
        ‖G‖ ^ 2 - ‖(1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)‖ ^ 2 +
          ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖ ^ 2 := by
  set M := Xᵀ * G with hM
  set S := (1 / 2 : ℝ) • (M + Gᵀ * X) with hS
  set K := (1 / 2 : ℝ) • (M - Gᵀ * X) with hK
  have hMt : Mᵀ = Gᵀ * X := by rw [hM, transpose_mul, transpose_transpose]
  have hXc : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  have hiso : ∀ A : Matrix n n ℝ, ‖X * A‖ = ‖A‖ :=
    frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hXc
  -- `M = S + K` and `Mᵀ = S - K`, with `S` symmetric and `K` skew-symmetric, so `⟪S, K⟫ = 0`.
  have hSK : M = S + K := by rw [hS, hK]; module
  have hSK' : Mᵀ = S - K := by rw [hMt, hS, hK]; module
  have hSherm : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hS, transpose_smul, transpose_add,
      ← hMt, transpose_transpose, add_comm]
  have hKskew : Kᴴ = -K := by
    rw [conjTranspose_eq_transpose_of_trivial, hK, transpose_smul, transpose_sub, ← hMt,
      transpose_transpose, ← smul_neg, neg_sub]
  have horth : ⟪S, K⟫ = 0 := hSherm.frobenius_real_inner_eq_zero_of_conjTranspose_eq_neg hKskew
  have hMS : ⟪M, S⟫ = ‖S‖ ^ 2 := by
    rw [hSK, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, horth, add_zero]
  -- The Riemannian gradient: `‖G - X S‖² = ‖G‖² - 2 ⟪M, S⟫ + ‖S‖²`.
  have h1 : ‖G - X * S‖ ^ 2 = ‖G‖ ^ 2 - ‖S‖ ^ 2 := by
    rw [norm_sub_sq_real, hiso, ← frobenius_inner_conjTranspose_mul_left,
      conjTranspose_eq_transpose_of_trivial, hMS]
    ring
  -- The normal component: `G = X M + C` with `⟪X M, C⟫ = ⟪M, Xᵀ C⟫ = 0`.
  have h2 : ‖G‖ ^ 2 = ‖S‖ ^ 2 + ‖K‖ ^ 2 + ‖G - X * M‖ ^ 2 := by
    have hC : ⟪X * M, G - X * M⟫ = 0 := by
      rw [real_inner_comm, ← frobenius_inner_conjTranspose_mul_left,
        conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, ← Matrix.mul_assoc, hX,
        Matrix.one_mul, ← hM, sub_self, inner_zero_left]
    have hG := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hC
    rw [add_sub_cancel, hiso] at hG
    have hMn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [← hSK] at hMn
    simp only [sq] at hG hMn ⊢
    linarith
  -- The skew measure: `‖N - Nᵀ‖² = 2 ‖G‖² - 2 ⟪N, Nᵀ⟫` with `N = G Xᵀ` and `⟪N, Nᵀ⟫ = ⟪M, Mᵀ⟫`.
  have h3 : 2 * ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ ^ 2 = ‖G‖ ^ 2 - ‖S‖ ^ 2 + ‖K‖ ^ 2 := by
    have hNt : (G * Xᵀ)ᵀ = X * Gᵀ := by rw [transpose_mul, transpose_transpose]
    have hN : ‖G * Xᵀ‖ = ‖G‖ := by
      rw [← frobenius_norm_transpose, hNt, frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hXc,
        frobenius_norm_transpose]
    have hNN : ⟪G * Xᵀ, (G * Xᵀ)ᵀ⟫ = ‖S‖ ^ 2 - ‖K‖ ^ 2 := by
      rw [hNt, ← conjTranspose_eq_transpose_of_trivial X, ← frobenius_inner_conjTranspose_mul_left,
        ← Matrix.mul_assoc, frobenius_inner_mul_conjTranspose_left,
        conjTranspose_eq_transpose_of_trivial,
        ← hM, ← hMt, hSK', hSK, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm K S]
      ring
    rw [norm_smul, mul_pow, norm_sub_sq_real, frobenius_norm_transpose, hN, hNN,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  exact ⟨h1, h2, h3⟩

/-- **The Riemannian gradient on the Stiefel manifold.** For `Xᵀ * X = 1`, the squared Frobenius
norm of `G - X * sym (Xᵀ * G)` is the squared norm of `skew (Xᵀ * G)` plus that of the normal
component `G - X * (Xᵀ * G)`. -/
theorem frobenius_norm_sub_mul_sym_sq (hX : Xᵀ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ ^ 2 =
      ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖ ^ 2 + ‖G - X * (Xᵀ * G)‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := frobenius_norm_sq_relations G hX
  linarith

/-- **The skew stationarity measure.** For `Xᵀ * X = 1`, the squared Frobenius norm of
`skew (G * Xᵀ)` is the squared norm of `skew (Xᵀ * G)` plus half that of the normal component
`G - X * (Xᵀ * G)`. -/
theorem frobenius_norm_skew_mul_transpose_sq (hX : Xᵀ * X = 1) :
    ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ ^ 2 =
      ‖(1 / 2 : ℝ) • (Xᵀ * G - Gᵀ * X)‖ ^ 2 + ‖G - X * (Xᵀ * G)‖ ^ 2 / 2 := by
  obtain ⟨-, h2, h3⟩ := frobenius_norm_sq_relations G hX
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

/-- For a square orthogonal matrix `X` (`Xᵀ * X = 1` and `X * Xᵀ = 1`), the skew stationarity
measure `skew (G * Xᵀ)` and the Riemannian gradient `G - X * sym (Xᵀ * G)` have the same
Frobenius norm. -/
theorem frobenius_norm_skew_mul_transpose_eq_of_mul_transpose_self_eq_one [DecidableEq m]
    (hX : Xᵀ * X = 1) (hX' : X * Xᵀ = 1) :
    ‖(1 / 2 : ℝ) • (G * Xᵀ - (G * Xᵀ)ᵀ)‖ =
      ‖G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))‖ := by
  have hC : G - X * (Xᵀ * G) = 0 := by rw [← Matrix.mul_assoc, hX', Matrix.one_mul, sub_self]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sub_mul_sym_sq G hX,
    frobenius_norm_skew_mul_transpose_sq G hX, hC, norm_zero]
  ring

end Matrix
