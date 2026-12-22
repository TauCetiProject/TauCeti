/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Algebra.Unipotent
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Scaled adjoint action of the general linear group

Multiplying conjugation by the determinant replaces the inverse matrix with the adjugate.
The resulting action agrees with conjugation on matrices of determinant one.
-/

public section

open Matrix Module

namespace TauCeti

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- Conjugation multiplied by the determinant. -/
noncomputable def detConjLinear : GeneralLinearGroup ι K →* End K (Matrix ι ι K) where
  toFun g := g.val.det • Units.conjLinear K g
  map_one' := by simp
  map_mul' := by
    intro g h
    simp [Matrix.det_mul, smul_smul, mul_comm g.val.det]

/-- Evaluation of the determinant multiple of conjugation. -/
theorem detConjLinear_eq_det_smul (g : GeneralLinearGroup ι K) :
    detConjLinear g = g.val.det • Units.conjLinear K g := (rfl)

/-- The scaled adjoint action sends `A` to `g * A * adjugate g`. -/
@[simp] theorem detConjLinear_apply (g : GeneralLinearGroup ι K) (A : Matrix ι ι K) :
    detConjLinear g A = g.val * A * g.val.adjugate := by
  rw [detConjLinear_eq_det_smul, LinearMap.smul_apply, Units.conjLinear_apply,
    Matrix.adjugate_eq_det_smul_of_mul_eq_one g.val_inv, Matrix.mul_smul]

/-- The scaled adjoint action and conjugation have the same submodule membership tests.
The determinant of an invertible matrix is a unit even over a commutative ring. -/
theorem detConjLinear_mem_iff {g : GeneralLinearGroup ι K} {A : Matrix ι ι K}
    {D : Submodule K (Matrix ι ι K)} :
    detConjLinear g A ∈ D ↔ Units.conjLinear K g A ∈ D := by
  rw [detConjLinear_eq_det_smul, LinearMap.smul_apply]
  exact D.smul_mem_iff_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)

/-- On matrices of determinant one the action is conjugation. -/
theorem detConjLinear_eq_conjLinear_of_det_eq_one {g : GeneralLinearGroup ι K}
    (hg : g.val.det = 1) : detConjLinear g = Units.conjLinear K g := by
  rw [detConjLinear_eq_det_smul, hg, one_smul]

end TauCeti
