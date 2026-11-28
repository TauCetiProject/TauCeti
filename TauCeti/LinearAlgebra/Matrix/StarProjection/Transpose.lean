/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Transposition of star projections

Over commutative coefficients, transposition induces an involutive permutation of the
star projections. For a commutative star semiring, it preserves projection orthogonality.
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

variable {n R : Type*} [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R]

variable (n R) in
/-- Transposition permutes the star projections in square matrices over commutative
coefficients. -/
def matrixTransposeStarProjection :
    Equiv.Perm {p : Matrix n n R // IsStarProjection p} :=
  Equiv.Perm.subtypePerm (Matrix.transposeAddEquiv n n R : Matrix n n R ≃ Matrix n n R)
    (fun p ↦ by simp)

/-- The permutation of star projections acts by matrix transpose. -/
@[simp]
theorem matrixTransposeStarProjection_apply (p : {p : Matrix n n R // IsStarProjection p}) :
    (matrixTransposeStarProjection n R p).val = p.valᵀ := by
  simp [matrixTransposeStarProjection]

variable (n R) in
/-- Composing the transposition permutation with itself gives the identity on projections. -/
@[simp]
theorem matrixTransposeStarProjection_trans_self :
    (matrixTransposeStarProjection n R).trans (matrixTransposeStarProjection n R) = .refl _ := by
  apply Equiv.ext
  intro p
  exact Subtype.ext (by simp)

variable (n R) in
/-- Transposition is its own inverse on the star projections. -/
@[simp]
theorem matrixTransposeStarProjection_symm :
    (matrixTransposeStarProjection n R).symm = matrixTransposeStarProjection n R := by
  apply Equiv.ext
  intro p
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (by simp)

end TauCeti

/-- The transposition permutation preserves and reflects orthogonality of star projections. -/
theorem TauCeti.matrixTransposeStarProjection_isStarOrtho_iff {n R : Type*} [Fintype n]
    [NonUnitalCommSemiring R] [StarRing R] (p q : {x : Matrix n n R // IsStarProjection x}) :
    IsStarOrtho (matrixTransposeStarProjection n R p).val
      (matrixTransposeStarProjection n R q).val ↔
      IsStarOrtho p.val q.val := by
  have hp := (matrixTransposeStarProjection n R p).property.isSelfAdjoint
  have hq := (matrixTransposeStarProjection n R q).property.isSelfAdjoint
  rw [hp.isStarOrtho_iff_mul_eq_zero hq,
    p.property.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero q.property.isSelfAdjoint]
  simpa only [matrixTransposeStarProjection_apply] using
    p.property.isSelfAdjoint.isHermitian.transpose_mul_eq_zero_iff
      q.property.isSelfAdjoint.isHermitian
