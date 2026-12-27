/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Partial traces of rank-one matrices

A vector on `n × m` is the column stacking `X.vec` of a matrix `X : Matrix m n R`, and the two
partial traces of a rank-one matrix built from such vectors are matrix products. In particular the
two partial traces of `x xᴴ`, for `x = X.vec`, are `(Xᴴ * X)ᵀ` and `X * Xᴴ`. In quantum mechanics
`x xᴴ` is a pure state of a bipartite system, and these are its two reduced density matrices.

## Main results

* `Matrix.partialTraceRight_vecMulVec_vec`, `Matrix.partialTraceLeft_vecMulVec_vec`: the two
  partial traces of the rank-one matrix of two vectorized matrices.
* `Matrix.partialTraceRight_vecMulVec_vec_star`, `Matrix.partialTraceLeft_vecMulVec_vec_star`: the
  two partial traces of `x xᴴ` for `x = X.vec`.
* `Matrix.partialTraceRight_vecMulVec_vec_transpose_star_eq_mul_conjTranspose`: the partial trace
  `X * Xᴴ` of `x xᴴ` for the vector `x` of the entries of `X`, `x (i, j) = X i j`.
-/

public section

namespace Matrix

variable {R m n : Type*}

/-- The partial trace over the second factor of the rank-one matrix of two vectorized matrices. -/
theorem partialTraceRight_vecMulVec_vec [NonUnitalNonAssocSemiring R] [Fintype m]
    (X Y : Matrix m n R) : partialTraceRight (vecMulVec X.vec Y.vec) = Xᵀ * Y := by
  ext
  simp [vecMulVec_apply, Matrix.mul_apply, vec]

/-- The partial trace over the first factor of the rank-one matrix of two vectorized matrices. -/
theorem partialTraceLeft_vecMulVec_vec [NonUnitalNonAssocSemiring R] [Fintype n]
    (X Y : Matrix m n R) : partialTraceLeft (vecMulVec X.vec Y.vec) = X * Yᵀ := by
  ext
  simp [vecMulVec_apply, Matrix.mul_apply, vec]

/-- The reduction to the first factor of the rank-one matrix `x xᴴ` of a vectorized matrix
`x = X.vec` is the transpose of the Gram matrix `Xᴴ * X`. -/
@[simp]
theorem partialTraceRight_vecMulVec_vec_star [NonUnitalNonAssocCommSemiring R] [Star R]
    [Fintype m] (X : Matrix m n R) :
    partialTraceRight (vecMulVec X.vec (star X.vec)) = (Xᴴ * X)ᵀ := by
  rw [star_vec, partialTraceRight_vecMulVec_vec, transpose_mul, conjTranspose_transpose]

/-- The reduction to the second factor of the rank-one matrix `x xᴴ` of a vectorized matrix
`x = X.vec` is `X * Xᴴ`. -/
@[simp]
theorem partialTraceLeft_vecMulVec_vec_star [NonUnitalNonAssocSemiring R] [Star R] [Fintype n]
    (X : Matrix m n R) : partialTraceLeft (vecMulVec X.vec (star X.vec)) = X * Xᴴ := by
  rw [star_vec, partialTraceLeft_vecMulVec_vec, ← conjTranspose_transpose, transpose_transpose]

/-- The reduction to the first factor of the rank-one matrix `x xᴴ`, where `x` has the entries of a
matrix `X`, `x (i, j) = X i j`, is `X * Xᴴ`. If `X` is the square root of a positive semidefinite
matrix `ρ`, then `X * Xᴴ = ρ`, and `x` is the canonical purification of `ρ`. -/
theorem partialTraceRight_vecMulVec_vec_transpose_star_eq_mul_conjTranspose
    [NonUnitalNonAssocSemiring R] [Star R] [Fintype n] (X : Matrix m n R) :
    partialTraceRight (vecMulVec Xᵀ.vec (star Xᵀ.vec)) = X * Xᴴ := by
  rw [star_vec, partialTraceRight_vecMulVec_vec, transpose_transpose, transpose_map,
    ← conjTranspose_transpose, transpose_transpose]

end Matrix
