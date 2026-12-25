/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Partial traces: exchanging and regrouping factors, and rank-one matrices

The two partial traces `Matrix.partialTraceRight` and `Matrix.partialTraceLeft` of a matrix on a
product index are exchanged by the swap of the two factors. On a product of three factors, the
one-factor reductions do not depend on the grouping of the factors.

A vector on `n × m` is the column stacking `X.vec` of a matrix `X : Matrix m n R`, and the two
partial traces of a rank-one matrix built from such vectors are matrix products. In particular the
two partial traces of `x xᴴ`, for `x = X.vec`, are `(Xᴴ * X)ᵀ` and `X * Xᴴ`. In quantum mechanics
`x xᴴ` is a pure state of a bipartite system, and these are its two reduced density matrices.

## Main results

* `Matrix.partialTraceRight_reindex_prodComm`, `Matrix.partialTraceLeft_reindex_prodComm`: the
  swap of the factors exchanges the two partial traces.
* `Matrix.partialTraceRight_reindex_prodAssoc`,
  `Matrix.partialTraceLeft_partialTraceLeft_reindex_prodAssoc`: the reductions of a matrix on
  three factors to the first and to the third factor.
* `Matrix.partialTraceRight_vecMulVec_vec_star`, `Matrix.partialTraceLeft_vecMulVec_vec_star`: the
  two partial traces of `x xᴴ` for `x = X.vec`.
-/

public section

namespace Matrix

variable {R m n o : Type*}

section Reindex

variable [AddCommMonoid R]

/-- Tracing out the second factor after swapping the two factors traces out the first one. -/
theorem partialTraceRight_reindex_prodComm [Fintype m] (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight (reindex (Equiv.prodComm m n) (Equiv.prodComm m n) Y) =
      Y.partialTraceLeft := by
  ext
  simp

/-- Tracing out the first factor after swapping the two factors traces out the second one. -/
theorem partialTraceLeft_reindex_prodComm [Fintype n] (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (reindex (Equiv.prodComm m n) (Equiv.prodComm m n) Y) =
      Y.partialTraceRight := by
  ext
  simp

variable [Fintype o]

/-- On a tripartite system indexed by `(m × n) × o`, tracing out the last two factors at once, after
regrouping to `m × (n × o)`, is the same as tracing out the third and then the second factor. -/
theorem partialTraceRight_reindex_prodAssoc [Fintype n] (Y : Matrix ((m × n) × o) ((m × n) × o) R) :
    partialTraceRight (reindex (Equiv.prodAssoc m n o) (Equiv.prodAssoc m n o) Y) =
      Y.partialTraceRight.partialTraceRight := by
  ext
  simp [Fintype.sum_prod_type]

omit [Fintype o] in
/-- On a tripartite system indexed by `(m × n) × o`, tracing out the first and then the second
factor, after regrouping to `m × (n × o)`, is the same as tracing out the first two factors at
once. -/
theorem partialTraceLeft_partialTraceLeft_reindex_prodAssoc [Fintype m] [Fintype n]
    (Y : Matrix ((m × n) × o) ((m × n) × o) R) :
    partialTraceLeft
        (reindex (Equiv.prodAssoc m n o) (Equiv.prodAssoc m n o) Y).partialTraceLeft =
      Y.partialTraceLeft := by
  ext
  simpa [Fintype.sum_prod_type] using Finset.sum_comm

end Reindex

section RankOne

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
theorem partialTraceRight_vecMulVec_vec_star [NonUnitalCommSemiring R] [StarRing R] [Fintype m]
    (X : Matrix m n R) : partialTraceRight (vecMulVec X.vec (star X.vec)) = (Xᴴ * X)ᵀ := by
  rw [transpose_mul, conjTranspose_transpose]
  exact partialTraceRight_vecMulVec_vec X (X.map star)

/-- The reduction to the second factor of the rank-one matrix `x xᴴ` of a vectorized matrix
`x = X.vec` is `X * Xᴴ`. -/
@[simp]
theorem partialTraceLeft_vecMulVec_vec_star [NonUnitalNonAssocSemiring R] [Star R] [Fintype n]
    (X : Matrix m n R) : partialTraceLeft (vecMulVec X.vec (star X.vec)) = X * Xᴴ :=
  partialTraceLeft_vecMulVec_vec X (X.map star)

end RankOne

end Matrix
