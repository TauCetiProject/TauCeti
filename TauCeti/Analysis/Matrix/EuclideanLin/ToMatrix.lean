/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reshaping Euclidean vectors into matrices, and Gram matrices of rows

A vector `x` of `EuclideanSpace 𝕜 (m × n)` is reshaped into the `m × n` matrix
`EuclideanSpace.toMatrix x` with entries `x (i, j)`. This is how a matrix with independent
standard Gaussian entries is obtained from the standard Gaussian measure of a Euclidean space.

The remaining lemmas describe real matrices through inner products. The bilinear form
`(u, v) ↦ ⟪v, A u⟫` of a matrix pairs its entries with the products `vᵢ uⱼ`. A matrix whose rows
are vectors `w p` maps `z` to the vector of inner products `⟪w p, z⟫`, and its product with its
transpose is the Gram matrix of the `w p`. For the rows `vₚ ⊗ uₚ`, this product is the entrywise
product of the Gram matrices of the `uₚ` and of the `vₚ`.

## Main definitions

* `EuclideanSpace.toMatrix`: the matrix with entries `x (i, j)`.

## Main results

* `EuclideanSpace.toMatrix_injective`, `EuclideanSpace.toMatrix_add`,
  `EuclideanSpace.toMatrix_smul`: `toMatrix` is an injective linear map.
* `EuclideanSpace.continuous_toMatrix`: `toMatrix` is continuous.
* `Matrix.inner_toEuclideanLin_eq_sum_prod`: `⟪v, A u⟫ = ∑_{(i, j)} vᵢ uⱼ Aᵢⱼ`.
* `Matrix.toEuclideanLin_of_apply`: the matrix with rows `w p` maps `z` to `(⟪w p, z⟫)ₚ`.
* `Matrix.of_mul_transpose_of_eq_gram`: that matrix times its transpose is `gram ℝ w`.
* `Matrix.of_mul_transpose_of_eq_gram_hadamard_gram`: for the rows `vₚ ⊗ uₚ` it is
  `gram ℝ u ⊙ gram ℝ v`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace EuclideanSpace

variable {𝕜 m n : Type*}

/-- The `m × n` matrix with entries `x (i, j)`, for `x` in `EuclideanSpace 𝕜 (m × n)`. -/
def toMatrix (x : EuclideanSpace 𝕜 (m × n)) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ x (i, j)

@[simp]
theorem toMatrix_apply (x : EuclideanSpace 𝕜 (m × n)) (i : m) (j : n) :
    toMatrix x i j = x (i, j) :=
  (rfl)

theorem toMatrix_injective : Function.Injective (toMatrix : EuclideanSpace 𝕜 (m × n) → _) :=
  fun _ _ h ↦ PiLp.ext fun q ↦ congrFun (congrFun h q.1) q.2

@[simp]
theorem toMatrix_inj {x y : EuclideanSpace 𝕜 (m × n)} : toMatrix x = toMatrix y ↔ x = y :=
  toMatrix_injective.eq_iff

@[simp]
theorem toMatrix_zero [AddCommGroup 𝕜] : toMatrix (0 : EuclideanSpace 𝕜 (m × n)) = 0 :=
  (rfl)

@[simp]
theorem toMatrix_add [AddCommGroup 𝕜] (x y : EuclideanSpace 𝕜 (m × n)) :
    toMatrix (x + y) = toMatrix x + toMatrix y :=
  (rfl)

@[simp]
theorem toMatrix_smul {R : Type*} [SMul R 𝕜] (c : R) (x : EuclideanSpace 𝕜 (m × n)) :
    toMatrix (c • x) = c • toMatrix x :=
  (rfl)

/-- `toMatrix` is continuous for the entrywise topology of matrices. -/
theorem continuous_toMatrix [TopologicalSpace 𝕜] :
    Continuous (toMatrix : EuclideanSpace 𝕜 (m × n) → _) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (i, j)

end EuclideanSpace

namespace Matrix

variable {ι m n k : Type*} [Fintype k]

/-- The bilinear form `(u, v) ↦ ⟪v, A u⟫` of a matrix pairs its entries with the products
`vᵢ uⱼ`, as one sum over the index pairs. Compare `Matrix.inner_toEuclideanLin_eq_sum`, which
sums over columns only. -/
theorem inner_toEuclideanLin_eq_sum_prod [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    ⟪v, A.toEuclideanLin u⟫ = ∑ q : m × n, v q.1 * u q.2 * A q.1 q.2 := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum,
    mul_comm, mul_assoc]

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

end Matrix
