/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Invariant.Basic

/-!
# The units fixed by the Galois group

Let `L/F` be a Galois extension of number fields. The units of `𝓞 L` fixed by `Gal(L/F)` are the
units of `𝓞 F`: a fixed unit and its inverse both come from `𝓞 F`. In terms of the representation of
`Gal(L/F)` on the `ℤ`-module `(𝓞 L)ˣ`, the extension of units from `𝓞 F` to `𝓞 L` is an isomorphism
from `(𝓞 F)ˣ` onto the invariants.

## Main definitions

* `TauCeti.NumberField.Units.invariantsUnitsEquiv`: the invariants of `Gal(L/F)` in `(𝓞 L)ˣ` are
  `(𝓞 F)ˣ`, as `ℤ`-modules.

## Main results

* `TauCeti.NumberField.Units.smul_unitsMap_algebraMap`: the Galois group fixes the units of `𝓞 F`.
* `TauCeti.NumberField.Units.exists_unitsMap_algebraMap_eq`: a fixed unit is a unit of `𝓞 F`.
* `TauCeti.NumberField.Units.coe_invariantsUnitsEquiv_symm_apply`,
  `TauCeti.NumberField.Units.unitsMap_invariantsUnitsEquiv_apply`: the isomorphism is the inverse of
  the extension of units.
-/

public noncomputable section

open NumberField Representation

namespace TauCeti.NumberField.Units

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The Galois group fixes the units of the base field. -/
@[simp]
theorem smul_unitsMap_algebraMap (σ : Gal(L/F)) (v : (𝓞 F)ˣ) :
    σ • Units.map (algebraMap (𝓞 F) (𝓞 L) : 𝓞 F →* 𝓞 L) v =
      Units.map (algebraMap (𝓞 F) (𝓞 L) : 𝓞 F →* 𝓞 L) v := by
  ext
  simp [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 F) F L]

variable [NumberField F] [NumberField L] [IsGalois F L]

/-- A unit of `𝓞 L` fixed by `Gal(L/F)` comes from a unit of `𝓞 F`. -/
theorem exists_unitsMap_algebraMap_eq {u : (𝓞 L)ˣ} (hu : ∀ σ : Gal(L/F), σ • u = u) :
    ∃ v : (𝓞 F)ˣ, Units.map (algebraMap (𝓞 F) (𝓞 L) : 𝓞 F →* 𝓞 L) v = u := by
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hfix (w : (𝓞 L)ˣ) (hw : ∀ σ : Gal(L/F), σ • w = w) :
      ∃ a : 𝓞 F, algebraMap (𝓞 F) (𝓞 L) a = w :=
    Algebra.IsInvariant.isInvariant (G := Gal(L/F)) (w : 𝓞 L) fun σ ↦ by rw [← Units.coe_smul, hw]
  obtain ⟨a, ha⟩ := hfix u hu
  obtain ⟨b, hb⟩ := hfix u⁻¹ fun σ ↦ by rw [smul_inv', hu]
  have hab : a * b = 1 := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L) <| by
    rw [map_mul, ha, hb, Units.mul_inv, map_one]
  exact ⟨Units.mkOfMulEqOne a b hab, Units.ext (by simpa using ha)⟩

variable (F L) in
/-- The extension of units from `𝓞 F` to `𝓞 L`, with values in the invariants of `Gal(L/F)`. -/
private def unitsToInvariants :
    Additive (𝓞 F)ˣ →ₗ[ℤ] (ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).invariants :=
  (Units.map (algebraMap (𝓞 F) (𝓞 L) : 𝓞 F →* 𝓞 L)).toAdditive.toIntLinearMap.codRestrict _
    fun v ↦ (mem_invariants _ _).2 fun σ ↦ by simp

omit [NumberField F] [NumberField L] [IsGalois F L] in
private theorem coe_unitsToInvariants_apply (v : Additive (𝓞 F)ˣ) :
    (unitsToInvariants F L v : Additive (𝓞 L)ˣ) =
      Additive.ofMul (Units.map (algebraMap (𝓞 F) (𝓞 L) : 𝓞 F →* 𝓞 L) v.toMul) := by
  simp [unitsToInvariants]

private theorem bijective_unitsToInvariants : Function.Bijective (unitsToInvariants F L) := by
  refine ⟨fun v w h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    rw [coe_unitsToInvariants_apply, coe_unitsToInvariants_apply] at h'
    exact Additive.toMul.injective <| Units.map_injective
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)) (Additive.ofMul.injective h')
  · obtain ⟨v, hv⟩ := exists_unitsMap_algebraMap_eq (F := F) (u := u.toMul) fun σ ↦
      Additive.ofMul.injective <| by
        rw [← ofMulDistribMulAction_apply_apply, (mem_invariants _ _).1 hu σ, ofMul_toMul]
    exact ⟨Additive.ofMul v, Subtype.ext <| by
      rw [coe_unitsToInvariants_apply, toMul_ofMul, hv, ofMul_toMul]⟩

variable (F L) in
/-- **The units of `L` fixed by `Gal(L/F)` are the units of `F`**, as `ℤ`-modules. The inverse is
the extension of units from `𝓞 F` to `𝓞 L`. -/
def invariantsUnitsEquiv :
    (ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).invariants ≃ₗ[ℤ] Additive (𝓞 F)ˣ :=
  (LinearEquiv.ofBijective _ bijective_unitsToInvariants).symm

/-- The inverse of `invariantsUnitsEquiv` is the extension of units from `𝓞 F` to `𝓞 L`. -/
@[simp]
theorem coe_invariantsUnitsEquiv_symm_apply (v : Additive (𝓞 F)ˣ) :
    ((invariantsUnitsEquiv F L).symm v : Additive (𝓞 L)ˣ) =
      Additive.ofMul (Units.map (algebraMap (𝓞 F) (𝓞 L) : 𝓞 F →* 𝓞 L) v.toMul) := by
  rw [invariantsUnitsEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    coe_unitsToInvariants_apply]

/-- The unit of `𝓞 F` given by `invariantsUnitsEquiv` extends to the invariant unit of `𝓞 L` it came
from. -/
@[simp]
theorem unitsMap_invariantsUnitsEquiv_apply
    (u : (ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).invariants) :
    Units.map (algebraMap (𝓞 F) (𝓞 L) : 𝓞 F →* 𝓞 L) (invariantsUnitsEquiv F L u).toMul =
      (u : Additive (𝓞 L)ˣ).toMul := by
  rw [← toMul_ofMul (Units.map _ _), ← coe_invariantsUnitsEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]

end TauCeti.NumberField.Units
