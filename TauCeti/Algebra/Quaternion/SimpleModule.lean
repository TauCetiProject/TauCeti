/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import TauCeti.RingTheory.SimpleModule.EndOpposite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Simple left Hamilton modules

A nonzero vector identifies a simple left Hamilton module with the regular module.
Its complex dimension is two for any complex action inducing the same real action.
Quaternion conjugation converts the opposite algebra of right multiplications into
the Hamilton algebra itself.
-/

noncomputable section

public section

open Quaternion

namespace IsSimpleModule

variable {V : Type*} [AddCommGroup V] [Module ℍ V] [Module ℝ V]
    [IsScalarTower ℝ ℍ V] [IsSimpleModule ℍ V] {v : V}

/-- A simple Hamilton module has complex dimension two whenever both scalar
actions restrict to the same real action. -/
theorem finrank_complex_eq_two (V : Type*) [AddCommGroup V] [Module ℍ V] [Module ℝ V]
    [IsScalarTower ℝ ℍ V] [IsSimpleModule ℍ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] :
    Module.finrank ℂ V = 2 := by
  have := IsSimpleModule.nontrivial ℍ V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex, ← ((smulEquiv ℍ hv).restrictScalars ℝ).finrank_eq,
    Quaternion.finrank_eq_four] at h
  omega

/-- Identify endomorphisms with quaternions by conjugating the coefficient
of the image of the chosen generator. -/
def endAlgEquivQuaternion (hv : v ≠ 0) : Module.End ℍ V ≃ₐ[ℝ] ℍ :=
  (endAlgEquivOpposite ℝ ℍ hv).trans Quaternion.starAe.symm

/-- The endomorphism attached to `a` sends the generator to its conjugate multiple.
By linearity it acts in coordinates by right multiplication by `star a`. -/
@[simp] theorem endAlgEquivQuaternion_symm_apply (hv : v ≠ 0) (a : ℍ) :
    (endAlgEquivQuaternion hv).symm a v = star a • v := by
  rw [endAlgEquivQuaternion, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm]
  rw [Quaternion.coe_starAe, Function.comp_apply, endAlgEquivOpposite_symm_apply]

/-- The conjugate of the coordinate of an endomorphism recovers its value on the generator. -/
@[simp] theorem endAlgEquivQuaternion_apply_smul (hv : v ≠ 0) (f : Module.End ℍ V) :
    star (endAlgEquivQuaternion hv f) • v = f v := by
  obtain ⟨a, rfl⟩ := (endAlgEquivQuaternion hv).symm.surjective f
  rw [AlgEquiv.apply_symm_apply, endAlgEquivQuaternion_symm_apply]

end IsSimpleModule
