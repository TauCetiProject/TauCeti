/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker products acting on matrices read row by row

A matrix `Z : Matrix m q R` read as a vector indexed by `m × q`, the entry `Z i j` sitting at the
index `(i, j)`, is `Function.uncurry Z`, which is Mathlib's column vectorization `Matrix.vec` of
the transpose `Zᵀ`. On such vectors the Kronecker product `M ⊗ₖ N` acts as `Z ↦ M Z Nᵀ`
(`Matrix.kronecker_mulVec_uncurry`), the form of Mathlib's `Matrix.kronecker_mulVec_vec` for
this reading.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R l m p q : Type*} [NonUnitalCommSemiring R] [Fintype m] [Fintype q]

/-- On a matrix `Z` read as the vector `(i, j) ↦ Z i j`, the Kronecker product `M ⊗ₖ N` acts as
`Z ↦ M Z Nᵀ`. -/
theorem kronecker_mulVec_uncurry (M : Matrix l m R) (N : Matrix p q R) (Z : Matrix m q R) :
    (M ⊗ₖ N) *ᵥ Function.uncurry Z = Function.uncurry (M * Z * Nᵀ) := by
  ext ⟨i, j⟩
  -- Unfold `*ᵥ` and the two readings of matrices as vectors at the index `(i, j)`.
  change ∑ k : m × q, (M ⊗ₖ N) (i, j) k * Z k.1 k.2 = (M * Z * Nᵀ) i j
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

end Matrix
