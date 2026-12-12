/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Projection.Equiv
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Transposition of star projections

Over commutative coefficients, transposition induces an involutive permutation of the
star projections. For a commutative star semiring, it preserves projection orthogonality.

* `Matrix.isStarProjection_transpose_iff`: transposition preserves and reflects matrix
  projections over commutative coefficients.
-/

public section

open scoped Matrix

/-- Over commutative coefficients, a square matrix is a star projection exactly when its
transpose is a star projection. -/
@[simp]
theorem Matrix.isStarProjection_transpose_iff {n R : Type*} [Fintype n] [AddCommMonoid R]
    [CommMagma R] [Star R] (p : Matrix n n R) :
    IsStarProjection pᵀ ↔ IsStarProjection p := by
  simp only [isStarProjection_iff, isIdempotentElem_iff, ← Matrix.transpose_mul,
    Matrix.transpose_inj, ← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.isHermitian_transpose_iff]

namespace TauCeti

/-- Transposition permutes the star projections in square matrices over commutative
coefficients. -/
def matrixTransposeStarProjectionPerm (n R : Type*)
    [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R] :
    Equiv.Perm {p : Matrix n n R // IsStarProjection p} :=
  starProjectionCongrUnop (Matrix.transposeStarMulEquiv n R)

/-- The permutation of star projections acts by matrix transpose. -/
@[simp]
theorem matrixTransposeStarProjectionPerm_apply {n R : Type*}
    [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R]
    (p : {p : Matrix n n R // IsStarProjection p}) :
    (matrixTransposeStarProjectionPerm n R p).val = p.valᵀ := by
  simp only [matrixTransposeStarProjectionPerm, starProjectionCongrUnop_apply,
    Matrix.transposeStarMulEquiv_apply, MulOpposite.unop_op]

/-- Transposing a star projection twice gives back the original projection. -/
theorem matrixTransposeStarProjectionPerm_involutive (n R : Type*)
    [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R] :
    Function.Involutive (matrixTransposeStarProjectionPerm n R) := by
  intro p
  apply Subtype.ext
  simp

/-- The inverse of the transpose permutation is the transpose permutation. -/
@[simp]
theorem matrixTransposeStarProjectionPerm_symm (n R : Type*)
    [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R] :
    (matrixTransposeStarProjectionPerm n R).symm = matrixTransposeStarProjectionPerm n R :=
  Function.Involutive.symm_eq_self_of_involutive _
    (matrixTransposeStarProjectionPerm_involutive n R)

end TauCeti
