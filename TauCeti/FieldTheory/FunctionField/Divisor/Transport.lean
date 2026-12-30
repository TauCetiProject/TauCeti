/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Transport of divisor classes on affine models

An isomorphism of function fields carrying one affine model onto another takes the
adic place of a prime to the adic place of its image. Consequently restriction to the
affine model commutes with transport on divisor classes. In particular, this computes
the action of a curve automorphism preserving the affine chart on ideal classes.
-/

public section

open IsDedekindDomain

namespace TauCeti

open AlgebraicGeometry WeilDivisor

variable {k k' F F' R R' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [CommRing R] [CommRing R'] [IsDedekindDomain R] [IsDedekindDomain R']
  [Algebra k F] [Algebra k' F'] [Algebra k R] [Algebra k' R']
  [Algebra R F] [Algebra R' F'] [IsScalarTower k R F] [IsScalarTower k' R' F']
  [IsFractionRing R F] [IsFractionRing R' F']
  (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))
  (e : R ≃+* R') (he : ∀ r, τ (algebraMap R F r) = algebraMap R' F' (e r))

include he

namespace Divisor

/-- Restricting a divisor class to an affine model commutes with isomorphisms of
function fields that identify the two models. On ideal classes the map is covariant. -/
theorem classGroupHom_classGroupEquivOfRingEquiv (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (c : (Place.orderSystem hF).ClassGroup) :
    classGroupHom R' hF' (classGroupEquivOfRingEquiv σ τ h hF hF' c) =
      (ClassGroup.mulEquiv e).toAdditive (classGroupHom R hF c) := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  induction D using induction_add_ofPoint with
  | zero => simp only [map_zero]
  | add_ofPoint D P =>
    simp only [map_add]
    suffices classGroupHom R' hF' (classGroupEquivOfRingEquiv σ τ h hF hF'
        ((Place.orderSystem hF).divisorClass (ofPoint P))) =
        (ClassGroup.mulEquiv e).toAdditive
          (classGroupHom R hF ((Place.orderSystem hF).divisorClass (ofPoint P))) by
      rw [this, add_left_inj]
    rw [classGroupEquivOfRingEquiv_divisorClass, domCongr_ofPoint]
    by_cases hP : ∀ r : R, algebraMap R F r ∈ P.integers
    · obtain ⟨v, rfl⟩ := (Place.exists_eq_ofPrime_iff k F P).mpr hP
      rw [Place.equivOfRingEquiv_ofPrime σ τ h e he,
        classGroupHom_divisorClass_ofPoint_ofPrime, classGroupHom_divisorClass_ofPoint_ofPrime,
        MulEquiv.toAdditive_apply_apply, toMul_ofMul, v.classGroupMk_eq_mk0,
        ClassGroup.mulEquiv_mk0, HeightOneSpectrum.classGroupMk_eq_mk0]
      exact congrArg (fun I ↦ Additive.ofMul (ClassGroup.mk0 I))
        (Subtype.ext (HeightOneSpectrum.asIdeal_equivOfRingEquiv e v))
    · obtain ⟨r, hr⟩ := not_forall.mp hP
      have hr' : algebraMap R' F' (e r) ∉ (Place.equivOfRingEquiv σ τ h P).integers := by
        rwa [← he, Place.mem_integers_iff, Place.valuation_equivOfRingEquiv,
          RingEquiv.symm_apply_apply, ← Place.mem_integers_iff]
      rw [classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF' ⟨_, hr'⟩,
        classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF ⟨_, hr⟩, map_zero]

/-- On affine models with a single rational place at infinity, the degree-zero
equivalence commutes with transport of divisor and ideal classes. -/
theorem degreeZeroClassGroupEquiv_degreeZeroClassGroupEquivOfRingEquiv
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') {P : Place k F} {P' : Place k' F'}
    (hP : {Q : Place k F | ∃ r : R, algebraMap R F r ∉ Q.integers} = {P}) (hdeg : P.degree = 1)
    (hP' : {Q : Place k' F' | ∃ r : R', algebraMap R' F' r ∉ Q.integers} = {P'})
    (hdeg' : P'.degree = 1) (c : (degreeClass hF).ker) :
    degreeZeroClassGroupEquiv R' hF' hP' hdeg'
      (degreeZeroClassGroupEquivOfRingEquiv σ τ h hF hF' c) =
      (ClassGroup.mulEquiv e).toAdditive (degreeZeroClassGroupEquiv R hF hP hdeg c) := by
  rw [degreeZeroClassGroupEquiv_apply, degreeZeroClassGroupEquiv_apply,
    coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    classGroupHom_classGroupEquivOfRingEquiv σ τ h e he]

end Divisor

end TauCeti
