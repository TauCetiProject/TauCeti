/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Stalk.FunctionField
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The divisorial valuation of a DVR stalk

A discrete valuation ring stalk on an integral scheme defines a valuation subring of the
function field of any birational base. The spectrum of this valuation ring maps to the base,
sending its closed point to the image of the point with the DVR stalk.
-/

public section

open CategoryTheory IsLocalRing TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f]

/-- The discrete valuation subring of `X.functionField` attached to a DVR stalk `η : Y`. -/
noncomputable def divisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] : ValuationSubring X.functionField :=
  ((IsDiscreteValuationRing.maximalIdeal (Y.presheaf.stalk η)).valuation
    Y.functionField).valuationSubring.comap f.functionFieldMap.hom

/-- Membership in the divisorial valuation ring is tested by pulling back to the source. -/
theorem mem_divisorialValuationSubring_iff (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)]
    {x : X.functionField} :
    x ∈ f.divisorialValuationSubring η ↔ f.functionFieldMap.hom x ∈
      ((IsDiscreteValuationRing.maximalIdeal (Y.presheaf.stalk η)).valuation
        Y.functionField).valuationSubring := by
  rw [divisorialValuationSubring, ValuationSubring.mem_comap]

variable [IsIso f.functionFieldMap]

/-- The canonical ring isomorphism `Y.presheaf.stalk η ≃+* divisorialValuationSubring f η`. -/
noncomputable def stalkEquivDivisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    Y.presheaf.stalk η ≃+* divisorialValuationSubring f η :=
  IsDiscreteValuationRing.equivValuationSubring.trans
    (f.functionFieldEquiv.restrict _ _ (fun _ ↦ by simp [divisorialValuationSubring])).symm

@[simp]
theorem coe_stalkEquivDivisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] (a : Y.presheaf.stalk η) :
    (stalkEquivDivisorialValuationSubring f η a : X.functionField) =
      (inv f.functionFieldMap).hom (algebraMap (Y.presheaf.stalk η) Y.functionField a) := by
  rw [stalkEquivDivisorialValuationSubring]
  exact f.functionFieldEquiv_symm_apply _

instance isDiscreteValuationRing_divisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    IsDiscreteValuationRing (divisorialValuationSubring f η) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (stalkEquivDivisorialValuationSubring f η)

/-- The composite `Spec V ≅ Spec 𝒪_{Y,η} ⟶ Y ⟶ X` for the divisorial valuation ring `V`. -/
noncomputable def divisorialCenterLift (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    Spec (.of (divisorialValuationSubring f η)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (stalkEquivDivisorialValuationSubring f η).toRingHom) ≫
    Y.fromSpecStalk η ≫ f

/-- The divisorial center lift factors through `Y.fromSpecStalk η ≫ f`. -/
theorem divisorialCenterLift_def (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    divisorialCenterLift f η =
      Spec.map (CommRingCat.ofHom (stalkEquivDivisorialValuationSubring f η).toRingHom) ≫
        Y.fromSpecStalk η ≫ f :=
  (rfl)

theorem divisorialCenterLift_fromBase (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    Spec.map (CommRingCat.ofHom (algebraMap (divisorialValuationSubring f η) X.functionField)) ≫
        divisorialCenterLift f η = fromBaseFunctionField (𝟙 X) := by
  have hcomp : CommRingCat.ofHom (stalkEquivDivisorialValuationSubring f η).toRingHom ≫
      CommRingCat.ofHom (algebraMap (divisorialValuationSubring f η) X.functionField) =
      CommRingCat.ofHom (algebraMap (Y.presheaf.stalk η) Y.functionField) ≫
        inv f.functionFieldMap :=
    CommRingCat.hom_ext (RingHom.ext fun a ↦ coe_stalkEquivDivisorialValuationSubring f η a)
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk η) Y.functionField)) ≫
      Y.fromSpecStalk η = Y.fromSpecStalk (genericPoint Y) :=
    Y.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes η)
  rw [divisorialCenterLift, ← Category.assoc, ← Spec.map_comp, hcomp, Spec.map_comp_assoc,
    reassoc_of% hspec, ← f.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
    IsIso.hom_inv_id, Spec.map_id, fromBaseFunctionField_id]
  exact Category.id_comp _

@[simp]
theorem divisorialCenterLift_closedPoint (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    divisorialCenterLift f η (closedPoint (CommRingCat.of (divisorialValuationSubring f η))) =
      f η := by
  have : IsLocalHom (stalkEquivDivisorialValuationSubring f η).toRingHom :=
    ⟨fun _ h ↦ by simpa using h.map (stalkEquivDivisorialValuationSubring f η).symm.toRingHom⟩
  have h1 : divisorialCenterLift f η = (Spec.map (CommRingCat.ofHom
      (stalkEquivDivisorialValuationSubring f η).toRingHom) ≫ Y.fromSpecStalk η) ≫ f := by
    rw [divisorialCenterLift, Category.assoc]
  rw [h1]
  refine (Scheme.Hom.comp_apply _ f _).trans (congrArg f ?_)
  exact (Scheme.Hom.comp_apply _ (Y.fromSpecStalk η) _).trans <| by
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

/-- The image of the stalk in the base function field is the divisorial valuation ring. -/
theorem stalkSubringOver_eq_divisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    f.stalkSubringOver η = (f.divisorialValuationSubring η).toSubring := by
  ext x
  rw [mem_stalkSubringOver_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [stalkToBaseFunctionField_apply, ← coe_stalkEquivDivisorialValuationSubring]
    exact Subtype.property _
  · intro hx
    obtain ⟨a, ha⟩ := (f.stalkEquivDivisorialValuationSubring η).surjective ⟨x, hx⟩
    refine ⟨a, ?_⟩
    rw [stalkToBaseFunctionField_apply, ← coe_stalkEquivDivisorialValuationSubring, ha]

/-- The image of an affine germ agrees with transport along the function field equivalence. -/
theorem coe_stalkEquivDivisorialValuationSubring_germ {η : Y}
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {W : Y.Opens} (hηW : η ∈ W) (r : Γ(Y, W)) :
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    (f.stalkEquivDivisorialValuationSubring η (Y.presheaf.germ W η hηW r) : X.functionField) =
      (f.functionFieldEquiv.symm.toRingHom.comp (Y.germToFunctionField W).hom) r := by
  intro
  simp [coe_stalkEquivDivisorialValuationSubring, Y.algebraMap_germ_eq_germToFunctionField hηW]

/-- The divisorial valuation ring is a localization of any affine chart around its center. -/
theorem exists_div_mem_range_of_isAffineOpen {η : Y}
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {W : Y.Opens} (hW : IsAffineOpen W)
    (hηW : η ∈ W) :
    let V := divisorialValuationSubring f η
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    let ιW : Γ(Y, W) →+* X.functionField :=
      f.functionFieldEquiv.symm.toRingHom.comp (Y.germToFunctionField W).hom
    ∀ x ∈ V, ∃ b ∈ ιW.range, ∃ t : V, (t : X.functionField) ∈ ιW.range ∧ IsUnit t ∧ x = b / t := by
  intro V _ ιW x hx
  obtain ⟨a, ha⟩ := (stalkEquivDivisorialValuationSubring f η).surjective ⟨x, hx⟩
  let _ := (Y.presheaf.germ W η hηW).hom.toAlgebra; have := hW.isLocalization_stalk ⟨η, hηW⟩
  obtain ⟨⟨num, ⟨den, hden⟩⟩, hnum⟩ :=
    IsLocalization.surj (hW.primeIdealOf ⟨η, hηW⟩).asIdeal.primeCompl a
  have hden_unit := IsLocalization.map_units (Y.presheaf.stalk η) ⟨den, hden⟩
  have hden_u : IsUnit (Y.presheaf.germ W η hηW den) := by
    simpa only [RingHom.algebraMap_toAlgebra (Y.presheaf.germ W η hηW).hom] using hden_unit
  let t : V := stalkEquivDivisorialValuationSubring f η (Y.presheaf.germ W η hηW den)
  have ht_eq : (t : X.functionField) = ιW den :=
    f.coe_stalkEquivDivisorialValuationSubring_germ hηW den
  refine ⟨ιW num, ⟨num, rfl⟩, t, ⟨den, ht_eq.symm⟩,
    hden_u.map (stalkEquivDivisorialValuationSubring f η).toRingHom, ?_⟩
  have hnum' : a * Y.presheaf.germ W η hηW den = Y.presheaf.germ W η hηW num := hnum
  have hn := congrArg (stalkEquivDivisorialValuationSubring f η) hnum'
  rw [map_mul, ha] at hn
  have ht0 : (t : X.functionField) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (hden_u.map (stalkEquivDivisorialValuationSubring f η).toRingHom).ne_zero
  rw [eq_div_iff ht0, ← f.coe_stalkEquivDivisorialValuationSubring_germ hηW num]
  exact congrArg Subtype.val hn

end AlgebraicGeometry.Scheme.Hom
