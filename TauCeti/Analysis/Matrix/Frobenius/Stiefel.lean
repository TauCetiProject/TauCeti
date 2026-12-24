/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# The Riemannian gradient on the Stiefel manifold and its skew-symmetric surrogate

Let `X` be a matrix with orthonormal columns, `Xᴴ * X = 1`, and let `G` be any matrix of the same
shape, typically the Euclidean gradient of a cost at `X`. The Riemannian gradient of the cost on
the Stiefel manifold, for the metric induced by the Frobenius inner product, is the projection
`G - X * sym (Xᴴ * G)` of `G` onto the tangent space at `X`, where `sym M = (M + Mᴴ) / 2`.
Iterations that avoid computing this projection move instead along the skew-Hermitian matrix
`skew (G * Xᴴ) = (G * Xᴴ - (G * Xᴴ)ᴴ) / 2`. This file shows that the two are comparable:

`‖G - X * sym (Xᴴ * G)‖² / 2 ≤ ‖skew (G * Xᴴ)‖² ≤ ‖G - X * sym (Xᴴ * G)‖²`

in the Frobenius norm. So a bound on the surrogate bounds the Riemannian gradient up to a factor
`√2`, and conversely. By the identities below, the gap in the first inequality is
`‖skew (Xᴴ * G)‖² / 2` and the gap in the second is `‖G - X * (Xᴴ * G)‖² / 2`.

Both bounds come from two exact identities. Write `A = skew (Xᴴ * G)` for the part of `G` along `X`
and `C = G - X * (Xᴴ * G)` for its part orthogonal to the columns of `X`. Then

* `‖G - X * sym (Xᴴ * G)‖² = ‖A‖² + ‖C‖²`, and
* `‖skew (G * Xᴴ)‖² = ‖A‖² + ‖C‖² / 2`.

For square `X` the part `C` vanishes and the two norms are equal. The proofs use that
multiplication by a matrix with orthonormal columns, on the left, or by its conjugate transpose,
on the right, preserves the Frobenius norm.

Over `ℝ`, the conjugate transpose is the transpose, and these are the statements for real
matrices.

## Main statements

* `Matrix.frobenius_norm_mul_of_conjTranspose_mul_self_eq_one`: left multiplication by a matrix
  with orthonormal columns preserves the Frobenius norm.
* `Matrix.frobenius_norm_sub_mul_smul_add_sq`: `‖G - X * sym (Xᴴ * G)‖² = ‖A‖² + ‖C‖²`.
* `Matrix.frobenius_norm_smul_mul_conjTranspose_sub_sq`: `‖skew (G * Xᴴ)‖² = ‖A‖² + ‖C‖² / 2`.
* `Matrix.frobenius_norm_sub_mul_smul_add_sq_div_two_le` and
  `Matrix.frobenius_norm_smul_mul_conjTranspose_sub_sq_le`: the two comparison bounds.
* `Matrix.frobenius_norm_smul_mul_conjTranspose_sub_eq`: equality for square `X`.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023, §7.3, (7.28): the Riemannian gradient on the Stiefel manifold.
* Y. Su and W. Huang, *An inexact Riemannian gradient descent algorithm on the Stiefel manifold
  with one Newton–Schulz iteration*, arXiv:2608.22774: descent along `skew (G * Xᴴ) * X`.
-/

public section

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] {X : Matrix m n 𝕜}

section Split

variable (G : Matrix m n 𝕜)

/-- The Riemannian gradient splits into a part along `X` and a part orthogonal to the columns of
`X`. -/
private lemma sub_mul_smul_add_eq :
    G - X * ((1 / 2 : ℝ) • (Xᴴ * G + Gᴴ * X)) =
      X * ((1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X)) + (G - X * (Xᴴ * G)) := by
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub]
  module

omit [Fintype n] in
/-- `skew (Xᴴ * G)` is skew-Hermitian. -/
private lemma conjTranspose_smul_sub :
    ((1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X))ᴴ = -((1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X)) := by
  rw [conjTranspose_smul, star_trivial, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, ← smul_neg, neg_sub]

end Split

variable [DecidableEq n]

/-- Left multiplication by a matrix with orthonormal columns preserves the Frobenius norm. -/
theorem frobenius_norm_mul_of_conjTranspose_mul_self_eq_one (hX : Xᴴ * X = 1)
    (M : Matrix n l 𝕜) : ‖X * M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← re_trace_conjTranspose_mul_self,
    ← re_trace_conjTranspose_mul_self, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul]

/-- Right multiplication by the conjugate transpose of a matrix with orthonormal columns preserves
the Frobenius norm. -/
theorem frobenius_norm_mul_conjTranspose_of_conjTranspose_mul_self_eq_one (hX : Xᴴ * X = 1)
    (M : Matrix l n 𝕜) : ‖M * Xᴴ‖ = ‖M‖ := by
  rw [← frobenius_norm_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hX, frobenius_norm_conjTranspose]

variable (G : Matrix m n 𝕜)

/-- The coordinates of the Riemannian gradient along `X` are `skew (Xᴴ * G)`. -/
private lemma conjTranspose_mul_sub_mul_smul_add (hX : Xᴴ * X = 1) :
    Xᴴ * (G - X * ((1 / 2 : ℝ) • (Xᴴ * G + Gᴴ * X))) = (1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X) := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul]
  module

/-- **The Riemannian gradient on the Stiefel manifold.** If `Xᴴ * X = 1`, the squared Frobenius
norm of `G - X * sym (Xᴴ * G)` is `‖skew (Xᴴ * G)‖² + ‖G - X * (Xᴴ * G)‖²`. -/
theorem frobenius_norm_sub_mul_smul_add_sq (hX : Xᴴ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᴴ * G + Gᴴ * X))‖ ^ 2 =
      ‖(1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X)‖ ^ 2 + ‖G - X * (Xᴴ * G)‖ ^ 2 := by
  have hC : Xᴴ * (G - X * (Xᴴ * G)) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self]
  have h : ⟪X * ((1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X)), G - X * (Xᴴ * G)⟫_𝕜 = 0 := by
    have := frobenius_inner_conjTranspose_mul_left Xᴴ ((1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X))
      (G - X * (Xᴴ * G))
    rw [conjTranspose_conjTranspose, hC, inner_zero_right] at this
    exact this
  rw [sub_mul_smul_add_eq, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,
    frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hX]

/-- Twice the squared norm of `skew (G * Xᴴ)` is the squared norm of the Riemannian gradient plus
that of `skew (Xᴴ * G)`. -/
private lemma two_mul_frobenius_norm_smul_mul_conjTranspose_sub_sq (hX : Xᴴ * X = 1) :
    2 * ‖(1 / 2 : ℝ) • (G * Xᴴ - (G * Xᴴ)ᴴ)‖ ^ 2 =
      ‖G - X * ((1 / 2 : ℝ) • (Xᴴ * G + Gᴴ * X))‖ ^ 2 +
        ‖(1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X)‖ ^ 2 := by
  set R := G - X * ((1 / 2 : ℝ) • (Xᴴ * G + Gᴴ * X)) with hR
  set A := (1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X)
  set T := R * Xᴴ with hT
  -- `G * Xᴴ` and `R * Xᴴ` differ by the Hermitian matrix `X * sym (Xᴴ * G) * Xᴴ`.
  have hskew : G * Xᴴ - (G * Xᴴ)ᴴ = T - Tᴴ := by
    simp only [hT, hR, Matrix.sub_mul, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_smul, star_trivial, conjTranspose_add,
      Matrix.mul_assoc]
    abel_nf
  -- The trace of `T * T` is that of `A * A`, since `Xᴴ * R = A`.
  have htr : (T * T).trace = (A * A).trace := by
    rw [hT, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc (Xᴴ * R), hR,
      conjTranspose_mul_sub_mul_smul_add G hX]
  have hinner : RCLike.re ⟪T, Tᴴ⟫_𝕜 = -‖A‖ ^ 2 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, ← conjTranspose_mul, trace_conjTranspose,
      RCLike.star_def, RCLike.conj_re, htr,
      ← neg_re_trace_mul_self_eq_frobenius_norm_sq_of_conjTranspose_eq_neg
        (conjTranspose_smul_sub G), neg_neg]
  rw [hskew, norm_smul, mul_pow, norm_sub_sq (𝕜 := 𝕜), hinner, frobenius_norm_conjTranspose,
    hT, frobenius_norm_mul_conjTranspose_of_conjTranspose_mul_self_eq_one hX]
  norm_num
  ring

/-- **The skew-Hermitian surrogate of the Riemannian gradient.** If `Xᴴ * X = 1`, the squared
Frobenius norm of `skew (G * Xᴴ)` is `‖skew (Xᴴ * G)‖² + ‖G - X * (Xᴴ * G)‖² / 2`. -/
theorem frobenius_norm_smul_mul_conjTranspose_sub_sq (hX : Xᴴ * X = 1) :
    ‖(1 / 2 : ℝ) • (G * Xᴴ - (G * Xᴴ)ᴴ)‖ ^ 2 =
      ‖(1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X)‖ ^ 2 + ‖G - X * (Xᴴ * G)‖ ^ 2 / 2 := by
  linarith [two_mul_frobenius_norm_smul_mul_conjTranspose_sub_sq G hX,
    frobenius_norm_sub_mul_smul_add_sq G hX]

/-- **The surrogate bounds the Riemannian gradient.** If `Xᴴ * X = 1`, then
`‖G - X * sym (Xᴴ * G)‖² / 2 ≤ ‖skew (G * Xᴴ)‖²`. -/
theorem frobenius_norm_sub_mul_smul_add_sq_div_two_le (hX : Xᴴ * X = 1) :
    ‖G - X * ((1 / 2 : ℝ) • (Xᴴ * G + Gᴴ * X))‖ ^ 2 / 2 ≤
      ‖(1 / 2 : ℝ) • (G * Xᴴ - (G * Xᴴ)ᴴ)‖ ^ 2 := by
  linarith [two_mul_frobenius_norm_smul_mul_conjTranspose_sub_sq G hX,
    sq_nonneg ‖(1 / 2 : ℝ) • (Xᴴ * G - Gᴴ * X)‖]

/-- **The Riemannian gradient bounds the surrogate.** If `Xᴴ * X = 1`, then
`‖skew (G * Xᴴ)‖² ≤ ‖G - X * sym (Xᴴ * G)‖²`. -/
theorem frobenius_norm_smul_mul_conjTranspose_sub_sq_le (hX : Xᴴ * X = 1) :
    ‖(1 / 2 : ℝ) • (G * Xᴴ - (G * Xᴴ)ᴴ)‖ ^ 2 ≤
      ‖G - X * ((1 / 2 : ℝ) • (Xᴴ * G + Gᴴ * X))‖ ^ 2 := by
  linarith [frobenius_norm_smul_mul_conjTranspose_sub_sq G hX,
    frobenius_norm_sub_mul_smul_add_sq G hX, sq_nonneg ‖G - X * (Xᴴ * G)‖]

/-- **The square case.** For a unitary matrix `X`, that is a square matrix with `Xᴴ * X = 1`, the
surrogate `skew (G * Xᴴ)` and the Riemannian gradient `G - X * sym (Xᴴ * G)` have the same
Frobenius norm. -/
theorem frobenius_norm_smul_mul_conjTranspose_sub_eq {X : Matrix n n 𝕜} (G : Matrix n n 𝕜)
    (hX : Xᴴ * X = 1) :
    ‖(1 / 2 : ℝ) • (G * Xᴴ - (G * Xᴴ)ᴴ)‖ = ‖G - X * ((1 / 2 : ℝ) • (Xᴴ * G + Gᴴ * X))‖ := by
  have hC : G - X * (Xᴴ * G) = 0 := by
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hX, Matrix.one_mul, sub_self]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    frobenius_norm_smul_mul_conjTranspose_sub_sq G hX, frobenius_norm_sub_mul_smul_add_sq G hX, hC,
    norm_zero]
  ring

end Matrix
