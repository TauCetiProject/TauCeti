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

end AlgebraicGeometry.Scheme.Hom
