/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import TauCeti.RingTheory.SimpleModule.EndOpposite
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Simple left modules over quaternion algebras

Let a quaternion algebra over a commutative ring have cancellation away from zero.
A nonzero vector identifies a simple torsion-free left module with the regular module.
Conjugation converts the opposite algebra of right multiplications into the quaternion
algebra itself. Over the reals, a complex vector space that is real-linearly isomorphic to a left
Hamilton module has twice its dimension. So a simple left Hamilton module has complex dimension two
for any compatible complex action.
-/

noncomputable section

public section

open Quaternion

/-- A complex vector space that is real-linearly isomorphic to a Hamilton module has twice its
dimension. If the dimensions are infinite, both sides are zero. -/
theorem LinearEquiv.finrank_complex_eq_two_mul_finrank_quaternion {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [AddCommGroup W] [Module ℝ W] [Module ℍ W]
    [IsScalarTower ℝ ℍ W] (e : V ≃ₗ[ℝ] W) :
    Module.finrank ℂ V = 2 * Module.finrank ℍ W := by
  have h := TauCeti.finrank_real_eq_two_mul_finrank_complex (V := V)
  rw [e.finrank_eq, ← Module.finrank_mul_finrank ℝ ℍ W, Quaternion.finrank_eq_four] at h
  omega

namespace IsSimpleModule

/-- A simple Hamilton module has complex dimension two whenever both scalar
actions restrict to the same real action. -/
theorem finrank_complex_eq_two (V : Type*) [AddCommGroup V] [Module ℍ V] [Module ℝ V]
    [IsScalarTower ℝ ℍ V] [IsSimpleModule ℍ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] :
    Module.finrank ℂ V = 2 := by
  rw [(LinearEquiv.refl ℝ V).finrank_complex_eq_two_mul_finrank_quaternion,
    isSimpleModule_iff_finrank_eq_one.1 inferInstance]

variable (R : Type*) [CommRing R] {c₁ c₂ c₃ : R} [IsCancelMulZero ℍ[R,c₁,c₂,c₃]]
    {V : Type*} [AddCommGroup V] [Module ℍ[R,c₁,c₂,c₃] V] [Module R V]
    [IsScalarTower R ℍ[R,c₁,c₂,c₃] V] [Module.IsTorsionFree ℍ[R,c₁,c₂,c₃] V]
    [IsSimpleModule ℍ[R,c₁,c₂,c₃] V] {v : V}

/-- Identify endomorphisms with quaternions by conjugating the coefficient
of the image of the chosen generator. -/
def endAlgEquivQuaternion (hv : v ≠ 0) : Module.End ℍ[R,c₁,c₂,c₃] V ≃ₐ[R] ℍ[R,c₁,c₂,c₃] :=
  (endAlgEquivOpposite R ℍ[R,c₁,c₂,c₃] hv).trans QuaternionAlgebra.starAe.symm

/-- The endomorphism attached to `a` sends the generator to its conjugate multiple.
By linearity it acts in coordinates by right multiplication by `star a`. -/
@[simp] theorem endAlgEquivQuaternion_symm_apply (hv : v ≠ 0) (a : ℍ[R,c₁,c₂,c₃]) :
    (endAlgEquivQuaternion R hv).symm a v = star a • v := by
  rw [endAlgEquivQuaternion, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm]
  rw [QuaternionAlgebra.coe_starAe, Function.comp_apply, endAlgEquivOpposite_symm_apply]

/-- The conjugate of the coordinate of an endomorphism recovers its value on the generator. -/
@[simp] theorem endAlgEquivQuaternion_apply_smul (hv : v ≠ 0)
    (f : Module.End ℍ[R,c₁,c₂,c₃] V) :
    star (endAlgEquivQuaternion R hv f) • v = f v := by
  obtain ⟨a, rfl⟩ :=
    (endAlgEquivQuaternion R (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) hv).symm.surjective f
  rw [AlgEquiv.apply_symm_apply, endAlgEquivQuaternion_symm_apply]

end IsSimpleModule
