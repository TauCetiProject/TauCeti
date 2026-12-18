/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# The Euclidean norm of the image of a vector through the rows of a matrix

The coordinates of the image `A v` of a vector under a rectangular matrix are the scalar products
`Aᵢ ⬝ v` of the rows of `A` with `v`, so the squared Euclidean norm of `A v` is the sum of the
squared norms of these scalar products. This is the form in which bounds on the rows of a matrix,
one row at a time, combine into a bound on `‖A v‖`.

For a real matrix whose rows are vectors `w p`, the image of `z` is the vector of inner products
`⟪w p, z⟫`, and the product of the matrix with its transpose is the Gram matrix of the `w p`.
For the rows `vₚ ⊗ uₚ`, this product is the entrywise product of the Gram matrices of the `uₚ`
and of the `vₚ`.

## Main results

* `Matrix.norm_toEuclideanLin_sq`: `‖A v‖ ^ 2 = ∑ i, ‖Aᵢ ⬝ v‖ ^ 2`.
* `Matrix.toEuclideanLin_of_apply`: the matrix with rows `w p` maps `z` to `(⟪w p, z⟫)ₚ`.
* `Matrix.of_mul_transpose_of_eq_gram`: that matrix times its transpose is `gram ℝ w`.
* `Matrix.of_mul_transpose_of_eq_gram_hadamard_gram`: for the rows `vₚ ⊗ uₚ` it is
  `gram ℝ u ⊙ gram ℝ v`.
* `Matrix.gram_hadamard_gram_increment_le_gram_add_gram_increment`: for unit vectors, the
  increments `A p p + A q q - 2 A p q` of `gram ℝ u ⊙ gram ℝ v` are at most those of
  `gram ℝ u + gram ℝ v`.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The squared Euclidean norm of the image of a vector `v` under a matrix `A` is the sum over
the rows of `A` of the squared norms of their scalar products with `v`. -/
theorem norm_toEuclideanLin_sq (A : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin A v‖ ^ 2 = ∑ i, ‖A i ⬝ᵥ v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ofLp_toLpLin, mulVec]

end Matrix

namespace Matrix

open scoped Matrix RealInnerProductSpace

variable {ι m n k : Type*} [Fintype k]

/-- The matrix whose rows are the vectors `w p` maps `z` to the vector of inner products
`⟪w p, z⟫`. -/
theorem toEuclideanLin_of_apply [DecidableEq k] (w : ι → EuclideanSpace ℝ k)
    (z : EuclideanSpace ℝ k) (p : ι) :
    (of fun p j ↦ w p j).toEuclideanLin z p = ⟪w p, z⟫ := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- The matrix whose rows are the vectors `w p`, times its transpose, is the Gram matrix of
`w`. -/
theorem of_mul_transpose_of_eq_gram (w : ι → EuclideanSpace ℝ k) :
    (of fun p j ↦ w p j) * (of fun p j ↦ w p j)ᵀ = gram ℝ w := by
  ext p q
  simp [Matrix.mul_apply, Matrix.gram_apply, PiLp.inner_apply, mul_comm]

/-- The matrix whose rows are the products `vₚ ⊗ uₚ`, times its transpose, is the entrywise
product of the Gram matrices of `u` and of `v`. -/
theorem of_mul_transpose_of_eq_gram_hadamard_gram [Fintype m] [Fintype n]
    (u : ι → EuclideanSpace ℝ n) (v : ι → EuclideanSpace ℝ m) :
    (of fun p (q : m × n) ↦ v p q.1 * u p q.2) * (of fun p (q : m × n) ↦ v p q.1 * u p q.2)ᵀ =
      gram ℝ u ⊙ gram ℝ v := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.hadamard_apply, Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    by ring)

/-- For unit vectors, the increments of `gram ℝ u ⊙ gram ℝ v` are at most those of
`gram ℝ u + gram ℝ v`: with `a = ⟪u p, u q⟫ ≤ 1` and `b = ⟪v p, v q⟫ ≤ 1` they read
`2 - 2 a b ≤ 4 - 2 a - 2 b`. -/
theorem gram_hadamard_gram_increment_le_gram_add_gram_increment [Fintype m] [Fintype n]
    {u : ι → EuclideanSpace ℝ n} {v : ι → EuclideanSpace ℝ m} (hu : ∀ p, ‖u p‖ = 1)
    (hv : ∀ p, ‖v p‖ = 1) (p q : ι) :
    (gram ℝ u ⊙ gram ℝ v) p p + (gram ℝ u ⊙ gram ℝ v) q q - 2 * (gram ℝ u ⊙ gram ℝ v) p q ≤
      (gram ℝ u + gram ℝ v) p p + (gram ℝ u + gram ℝ v) q q -
        2 * (gram ℝ u + gram ℝ v) p q := by
  have ha : ⟪u p, u q⟫ ≤ 1 := by simpa [hu] using real_inner_le_norm (u p) (u q)
  have hb : ⟪v p, v q⟫ ≤ 1 := by simpa [hv] using real_inner_le_norm (v p) (v q)
  simp only [hadamard_apply, Matrix.add_apply, gram_apply, real_inner_self_eq_norm_sq, hu, hv]
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]

end Matrix
