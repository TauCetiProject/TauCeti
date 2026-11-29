/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Transposition of star projections

Over commutative coefficients, transposition induces an involutive permutation of the
star projections. For a commutative star semiring, it preserves projection orthogonality.
-/

public section

open scoped Matrix

namespace TauCeti

variable {n R : Type*} [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R]

variable (n R) in
/-- Transposition permutes the star projections in square matrices over commutative
coefficients. -/
def matrixTransposeStarProjectionPerm :
    Equiv.Perm {p : Matrix n n R // IsStarProjection p} :=
  (Matrix.transposeAddEquiv n n R : Matrix n n R ≃ Matrix n n R).subtypeEquiv
    fun p ↦ (Matrix.isStarProjection_transpose_iff p).symm

/-- The permutation of star projections acts by matrix transpose. -/
@[simp]
theorem matrixTransposeStarProjectionPerm_apply (p : {p : Matrix n n R // IsStarProjection p}) :
    (matrixTransposeStarProjectionPerm n R p).val = p.valᵀ := by
  have h := Equiv.subtypeEquiv_apply
    (Matrix.transposeAddEquiv n n R : Matrix n n R ≃ Matrix n n R)
    (fun x ↦ (Matrix.isStarProjection_transpose_iff x).symm) p
  exact (congrArg Subtype.val h).trans (Matrix.transposeAddEquiv_apply n n R p.val)

variable (n R) in
/-- Transposition is its own inverse on the star projections. -/
@[simp]
theorem matrixTransposeStarProjectionPerm_symm :
    (matrixTransposeStarProjectionPerm n R).symm = matrixTransposeStarProjectionPerm n R :=
  Equiv.subtypeEquiv_symm (Matrix.transposeAddEquiv n n R : Matrix n n R ≃ Matrix n n R) _

variable (n R) in
/-- Composing the transposition permutation with itself gives the identity on projections. -/
@[simp]
theorem matrixTransposeStarProjectionPerm_trans_self :
    (matrixTransposeStarProjectionPerm n R).trans (matrixTransposeStarProjectionPerm n R) =
      .refl _ := by
  nth_rw 2 [← matrixTransposeStarProjectionPerm_symm]
  exact Equiv.self_trans_symm _

end TauCeti

/-- The transposition permutation preserves and reflects orthogonality of star projections. -/
@[simp↓]
theorem TauCeti.isStarOrtho_matrixTransposeStarProjection_iff {n R : Type*} [Fintype n]
    [NonUnitalCommSemiring R] [StarRing R] (p q : {x : Matrix n n R // IsStarProjection x}) :
    IsStarOrtho (matrixTransposeStarProjectionPerm n R p).val
      (matrixTransposeStarProjectionPerm n R q).val ↔
      IsStarOrtho p.val q.val := by
  simpa only [matrixTransposeStarProjectionPerm_apply] using
    Matrix.isStarOrtho_transpose_transpose_iff p.val q.val
