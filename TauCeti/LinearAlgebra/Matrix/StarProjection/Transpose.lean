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
-/

public section

open scoped Matrix

namespace TauCeti

/-- Transposition permutes the star projections in square matrices over commutative
coefficients. -/
def matrixTransposeStarProjectionPerm (n R : Type*)
    [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R] :
    Equiv.Perm {p : Matrix n n R // IsStarProjection p} :=
  (Matrix.transposeStarMulEquiv n R).starProjectionCongrUnop

/-- The permutation of star projections acts by matrix transpose. -/
@[simp]
theorem matrixTransposeStarProjectionPerm_apply {n R : Type*}
    [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R]
    (p : {p : Matrix n n R // IsStarProjection p}) :
    (matrixTransposeStarProjectionPerm n R p).val = p.valᵀ := by
  simp only [matrixTransposeStarProjectionPerm, StarMulEquiv.starProjectionCongrUnop_apply,
    Matrix.transposeStarMulEquiv_apply, MulOpposite.unop_op]

/-- The transposition permutation preserves and reflects orthogonality of star projections. -/
@[simp↓]
theorem isStarOrtho_matrixTransposeStarProjectionPerm_iff {n R : Type*} [Fintype n]
    [NonUnitalCommSemiring R] [StarRing R] (p q : {x : Matrix n n R // IsStarProjection x}) :
    IsStarOrtho (matrixTransposeStarProjectionPerm n R p).val
      (matrixTransposeStarProjectionPerm n R q).val ↔
      IsStarOrtho p.val q.val :=
  (Matrix.transposeStarMulEquiv n R).isStarOrtho_starProjectionCongrUnop_iff p q

end TauCeti
