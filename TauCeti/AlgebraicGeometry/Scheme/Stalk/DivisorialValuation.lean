/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public import TauCeti.AlgebraicGeometry.Scheme.Stalk.FunctionField
public import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The divisorial valuation of a DVR stalk

For a dominant morphism `f : Y ⟶ X` of integral schemes, a DVR stalk at `η` defines a valuation
subring `V` of the base function field by pullback. When `f` is birational, `V` is a DVR
isomorphic to `𝒪_{Y,η}`. The lift `Spec V ⟶ X` sends the closed point to `f η` and starts
Zariski's sequence of blowups at the valuation centers. The stalk isomorphism lets us
compare orders of vanishing on different birational models.
-/

public section

open CategoryTheory IsLocalRing TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f]

/-- The valuation subring of `X.functionField` obtained by pulling back the valuation of the DVR
stalk at `η : Y` along `f`. It is a DVR when `f` is birational. -/
noncomputable def divisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] : ValuationSubring X.functionField :=
  ((IsDiscreteValuationRing.maximalIdeal (Y.presheaf.stalk η)).valuation
    Y.functionField).valuationSubring.comap f.functionFieldMap.hom

theorem divisorialValuationSubring_def (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    f.divisorialValuationSubring η =
      ((IsDiscreteValuationRing.maximalIdeal (Y.presheaf.stalk η)).valuation
        Y.functionField).valuationSubring.comap f.functionFieldMap.hom := (rfl)

/-- Membership in the divisorial valuation ring is tested by pulling back to the source. -/
theorem mem_divisorialValuationSubring_iff (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)]
    {x : X.functionField} :
    x ∈ f.divisorialValuationSubring η ↔ f.functionFieldMap.hom x ∈
      ((IsDiscreteValuationRing.maximalIdeal (Y.presheaf.stalk η)).valuation
        Y.functionField).valuationSubring := by
  rw [divisorialValuationSubring, ValuationSubring.mem_comap]

/-- For the identity morphism the subring is the valuation ring of the DVR stalk. -/
@[simp]
theorem divisorialValuationSubring_id (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    divisorialValuationSubring (𝟙 Y) η =
      ((IsDiscreteValuationRing.maximalIdeal (Y.presheaf.stalk η)).valuation
        Y.functionField).valuationSubring := by
  ext
  simp [mem_divisorialValuationSubring_iff]

/-- Composition pulls the valuation subring back along the second function field map. -/
theorem divisorialValuationSubring_comp {Z : Scheme.{u}} [IsIntegral Z] (g : X ⟶ Z)
    [IsDominant g] (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    (f ≫ g).divisorialValuationSubring η =
      (f.divisorialValuationSubring η).comap g.functionFieldMap.hom := by
  ext
  simp [ValuationSubring.mem_comap, mem_divisorialValuationSubring_iff]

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
  rw [stalkEquivDivisorialValuationSubring, RingEquiv.trans_apply,
    RingEquiv.restrict_symm_apply_coe, IsDiscreteValuationRing.coe_equivValuationSubring,
    f.functionFieldEquiv_symm_apply]

@[simp]
theorem algebraMap_stalkEquivDivisorialValuationSubring_symm (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] (a : f.divisorialValuationSubring η) :
    algebraMap (Y.presheaf.stalk η) Y.functionField
      ((f.stalkEquivDivisorialValuationSubring η).symm a) = f.functionFieldMap.hom a := by
  have h := f.coe_stalkEquivDivisorialValuationSubring η
    ((f.stalkEquivDivisorialValuationSubring η).symm a)
  rw [RingEquiv.apply_symm_apply] at h
  rw [h]
  simp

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

private theorem stalkEquivDivisorialValuationSubring_comp (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    CommRingCat.ofHom (stalkEquivDivisorialValuationSubring f η).toRingHom ≫
      CommRingCat.ofHom (algebraMap (divisorialValuationSubring f η) X.functionField) =
      CommRingCat.ofHom (algebraMap (Y.presheaf.stalk η) Y.functionField) ≫
        inv f.functionFieldMap :=
    CommRingCat.hom_ext (RingHom.ext fun a ↦ coe_stalkEquivDivisorialValuationSubring f η a)

/-- The divisorial center lift restricts to the generic point of `X`. -/
theorem specMap_comp_divisorialCenterLift (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    Spec.map (CommRingCat.ofHom (algebraMap (divisorialValuationSubring f η) X.functionField)) ≫
        divisorialCenterLift f η = AlgebraicGeometry.Scheme.fromSpecFunctionField X := by
  rw [divisorialCenterLift, ← Category.assoc, ← Spec.map_comp,
    stalkEquivDivisorialValuationSubring_comp, Spec.map_comp_assoc]
  -- The stalk algebra map to the function field reduces to specialization at the generic point.
  erw [Y.SpecMap_stalkSpecializes_fromSpecStalk_assoc (genericPoint_specializes η)]
  rw [← f.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc]
  simp only [IsIso.hom_inv_id, Spec.map_id,
    AlgebraicGeometry.Scheme.fromSpecFunctionField_def]
  exact Category.id_comp _

/-- The lift sends the closed point of the valuation ring to the image of `η`. -/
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

/-- The image of the germ of a section over an open `W` containing `η` agrees with transport
along the function field equivalence. -/
theorem coe_stalkEquivDivisorialValuationSubring_germ {η : Y}
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {W : Y.Opens} (hηW : η ∈ W) (r : Γ(Y, W)) :
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    (f.stalkEquivDivisorialValuationSubring η (Y.presheaf.germ W η hηW r) : X.functionField) =
      f.sectionToBaseFunctionField W r := by
  intro
  rw [coe_stalkEquivDivisorialValuationSubring, ← stalkToBaseFunctionField_apply,
    stalkToBaseFunctionField_germ]

/-- Every element of the divisorial valuation ring is `b / t`, with `b` and `t` from sections
on an affine open of `Y` containing `η` and `t` a unit of the valuation ring. -/
theorem exists_eq_div_sectionToBaseFunctionField_of_mem_divisorialValuationSubring {η : Y}
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {W : Y.Opens} (hW : IsAffineOpen W)
    (hηW : η ∈ W) :
    let V := divisorialValuationSubring f η
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    ∀ x ∈ V, ∃ b ∈ (f.sectionToBaseFunctionField W).range, ∃ t : V,
      (t : X.functionField) ∈ (f.sectionToBaseFunctionField W).range ∧ IsUnit t ∧ x = b / t := by
  intro V _ x hx
  obtain ⟨a, ha⟩ := (stalkEquivDivisorialValuationSubring f η).surjective ⟨x, hx⟩
  obtain ⟨num, den, _, hden_u, hnum⟩ := hW.exists_mul_germ_eq_germ hηW a
  let t : V := stalkEquivDivisorialValuationSubring f η (Y.presheaf.germ W η hηW den)
  have ht_eq : (t : X.functionField) = f.sectionToBaseFunctionField W den :=
    f.coe_stalkEquivDivisorialValuationSubring_germ hηW den
  refine ⟨f.sectionToBaseFunctionField W num, ⟨num, rfl⟩, t, ⟨den, ht_eq.symm⟩,
    hden_u.map (stalkEquivDivisorialValuationSubring f η).toRingHom, ?_⟩
  have hn := congrArg (stalkEquivDivisorialValuationSubring f η) hnum
  rw [map_mul, ha] at hn
  have ht0 : (t : X.functionField) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (hden_u.map (stalkEquivDivisorialValuationSubring f η).toRingHom).ne_zero
  rw [eq_div_iff ht0, ← f.coe_stalkEquivDivisorialValuationSubring_germ hηW num]
  exact congrArg Subtype.val hn

end AlgebraicGeometry.Scheme.Hom
