/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# Stalk subrings of the base function field

Along a dominant morphism inducing an isomorphism on generic stalks, a stalk on the source
embeds in the base function field. The resulting subrings compare under composition and under
lifts from the spectrum of a valuation ring.
-/

public section

open CategoryTheory IsLocalRing TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} [IrreducibleSpace X]

/-- The embedding of `𝒪_{Y,y}` into the generic stalk of the irreducible base `X`, along a
dominant morphism `p : Y ⟶ X` inducing an isomorphism on generic stalks. -/
noncomputable def stalkToBaseFunctionField [IsIntegral Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) : Y.presheaf.stalk y →+* X.functionField :=
  (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) Y.functionField) ≫ inv p.functionFieldMap).hom

@[simp]
theorem stalkToBaseFunctionField_apply [IsIntegral Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) (a : Y.presheaf.stalk y) :
    stalkToBaseFunctionField p y a =
      (inv p.functionFieldMap).hom (algebraMap (Y.presheaf.stalk y) Y.functionField a) := by
  rw [stalkToBaseFunctionField, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]

theorem stalkToBaseFunctionField_injective [IsIntegral Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) : Function.Injective (stalkToBaseFunctionField p y) :=
  (ConcreteCategory.bijective_of_isIso (inv p.functionFieldMap)).injective.comp
    (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField)

/-- The stalk `𝒪_{Y,y}` viewed as a subring of `X.functionField`. -/
noncomputable def stalkSubringOver [IsIntegral Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) : Subring X.functionField :=
  (stalkToBaseFunctionField p y).range

/-- Membership in the stalk subring is witnessed by an element of the stalk. -/
theorem mem_stalkSubringOver_iff [IsIntegral Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] {y : Y} {a : X.functionField} :
    a ∈ p.stalkSubringOver y ↔ ∃ b, p.stalkToBaseFunctionField y b = a := by
  rw [stalkSubringOver, RingHom.mem_range]

/-- The image of each stalk element lies in the stalk subring. -/
theorem stalkToBaseFunctionField_mem_stalkSubringOver [IsIntegral Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) (a : Y.presheaf.stalk y) :
    p.stalkToBaseFunctionField y a ∈ p.stalkSubringOver y :=
  p.mem_stalkSubringOver_iff.mpr ⟨a, rfl⟩

/-- Compatibility of `stalkSubringOver` with composition along `q : Z ⟶ Y` sending `z ↦ y`. -/
theorem stalkSubringOver_le_comp [IsIntegral Y] [IsIntegral Z] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (q : Z ⟶ Y) [IsDominant q] [IsIso q.functionFieldMap]
    {z : Z} {y : Y} (hqz : q z = y) : stalkSubringOver p y ≤ stalkSubringOver (q ≫ p) z := by
  intro b hb
  obtain ⟨a, rfl⟩ := (p.mem_stalkSubringOver_iff).mp hb
  apply ((q ≫ p).mem_stalkSubringOver_iff).mpr
  let e := Y.presheaf.stalkSpecializes (specializes_of_eq hqz)
  refine ⟨q.stalkMap z (e a), ?_⟩
  have hinv_q : (inv q.functionFieldMap).hom
      (algebraMap (Z.presheaf.stalk z) Z.functionField (q.stalkMap z (e a))) =
      algebraMap (Y.presheaf.stalk y) Y.functionField a := by
    rw [← q.functionFieldMap_algebraMap_stalk z (e a),
      ← Scheme.algebraMap_stalkSpecializes (specializes_of_eq hqz) a, ← RingHom.comp_apply,
      ← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id, RingHom.id_apply]
  simp only [stalkToBaseFunctionField_apply, Scheme.Hom.functionFieldMap_comp, IsIso.inv_comp,
    CommRingCat.hom_comp, RingHom.comp_apply, hinv_q]

section ValuativeLift

variable [IsIntegral X]

variable [IsIntegral Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]
  {V : ValuationSubring X.functionField} (l : Spec (.of V) ⟶ Y)
  (hl : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l = fromBaseFunctionField p)

include hl in
/-- Along a valuative lift `l : Spec V ⟶ Y`, the stalk at the center maps into `V`. -/
theorem stalkSubringOver_le_of_lift :
    stalkSubringOver p (l (closedPoint (CommRingCat.of V))) ≤ V.toSubring := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨v, hv⟩ := p.functionFieldEquiv_symm_algebraMap_stalk_mem_range_of_specMap_eq
    (algebraMap V X.functionField) l hl a
  rw [stalkToBaseFunctionField_apply, ← p.functionFieldEquiv_symm_apply, ← hv]
  exact v.property

include hl in
/-- Units in `V` lying in `stalkSubringOver` at the center are units in `stalkSubringOver`. -/
theorem inv_mem_stalkSubringOver_of_isUnit {x : X.functionField}
    (hx : x ∈ stalkSubringOver p (l (closedPoint (CommRingCat.of V))))
    (hunit : IsUnit (⟨x, stalkSubringOver_le_of_lift p l hl hx⟩ : V)) :
    x⁻¹ ∈ stalkSubringOver p (l (closedPoint (CommRingCat.of V))) := by
  obtain ⟨a, rfl⟩ := hx
  have haV : Scheme.stalkClosedPointTo l a =
      ⟨_, stalkSubringOver_le_of_lift p l hl ⟨a, rfl⟩⟩ := Subtype.ext <|
    congrArg (fun f : Y.presheaf.stalk (l (closedPoint (CommRingCat.of V))) ⟶ X.functionField ↦ f a)
      (p.stalkClosedPointTo_comp_of_specMap_eq (algebraMap V X.functionField) l hl)
  obtain ⟨u, hu⟩ := isUnit_of_map_unit (Scheme.stalkClosedPointTo l).hom a (haV ▸ hunit)
  exact ⟨(u⁻¹ : _), (inv_eq_of_mul_eq_one_right (by rw [← map_mul, ← hu, u.mul_inv, map_one])).symm⟩

include hl in
/-- When `V` is a DVR, the stalk at the center of `l : Spec V ⟶ Y` has positive Krull dimension. -/
theorem ringKrullDim_pos_of_lift [IsDiscreteValuationRing V] :
    0 < ringKrullDim (Y.presheaf.stalk (l (closedPoint (CommRingCat.of V)))) := by
  by_contra h
  have hle := not_lt.mp h
  rw [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_zero, WithBot.coe_le_coe] at hle
  have hgen : l (closedPoint (CommRingCat.of V)) = genericPoint Y :=
    Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp (le_antisymm hle bot_le))
  have hsurj : stalkSubringOver p (l (closedPoint (CommRingCat.of V))) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hfield : IsField (Y.presheaf.stalk (l (closedPoint (CommRingCat.of V)))) := by
      rw [hgen]; exact Field.toIsField _
    obtain ⟨a, ha⟩ := (IsFractionRing.surjective_iff_isField
      (R := Y.presheaf.stalk (l (closedPoint (CommRingCat.of V))))
      (K := Y.functionField)).mpr hfield (p.functionFieldMap.hom x)
    refine ⟨a, ?_⟩
    rw [stalkToBaseFunctionField_apply, ha, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
      IsIso.hom_inv_id, CommRingCat.hom_id, RingHom.id_apply]
  exact IsDiscreteValuationRing.not_isField V <|
    (eq_top_iff.mpr fun x _ ↦ stalkSubringOver_le_of_lift p l hl (hsurj.symm ▸ trivial) :
      V = ⊤) ▸ Field.toIsField (⊤ : ValuationSubring X.functionField)

/-- Elements of an affine chart containing the valuative lift map into the stalk subring
at the image of the closed point. -/
theorem coe_ringHom_mem_stalkSubringOver_of_specMap_comp {Y' : Scheme.{u}} [IsIntegral Y']
    (p' : Y' ⟶ X) [IsDominant p'] [IsIso p'.functionFieldMap]
    {V : ValuationSubring X.functionField} {B : Type u} [CommRing B]
    (c : Spec (.of B) ⟶ Y') [IsOpenImmersion c] (ψ : B →+* V)
    (hl' : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫
      (Spec.map (CommRingCat.ofHom ψ) ≫ c) = fromBaseFunctionField p') (z : B) :
    (ψ z : X.functionField) ∈ stalkSubringOver p'
      ((Spec.map (CommRingCat.ofHom ψ) ≫ c) (closedPoint (CommRingCat.of V))) := by
  let w : Spec (.of B) := Spec.map (CommRingCat.ofHom ψ) (closedPoint (CommRingCat.of V))
  have : IsIso (c.stalkMap w) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := c)).mp inferInstance).2 w
  let x0 : (Spec (.of B)).presheaf.stalk w :=
    ((Spec (.of B)).presheaf.germ ⊤ w trivial) ((Scheme.ΓSpecIso (.of B)).inv z)
  let a := (inv (c.stalkMap w)) x0
  refine ⟨a, ?_⟩
  have hcomp := congrArg (fun f : Y'.presheaf.stalk _ ⟶ X.functionField ↦ (f a : X.functionField))
    (p'.stalkClosedPointTo_comp_of_specMap_eq (algebraMap V X.functionField)
      (Spec.map (CommRingCat.ofHom ψ) ≫ c) hl')
  have hstalk := congrArg (fun g : Y'.presheaf.stalk (c w) ⟶ .of V ↦ g a)
    (Scheme.stalkClosedPointTo_comp (Spec.map (CommRingCat.ofHom ψ)) c)
  have hinv_x0 : c.stalkMap w a = x0 :=
    congrArg (fun g : (Spec (.of B)).presheaf.stalk w ⟶ _ ↦ g x0) (IsIso.inv_hom_id (c.stalkMap w))
  have hgerm := congrArg (fun g : Γ(Spec (.of B), ⊤) ⟶ CommRingCat.of V ↦
      g ((Scheme.ΓSpecIso (.of B)).inv z))
    (Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom ψ))
  have hB : ψ ((Scheme.ΓSpecIso (.of B)).hom ((Scheme.ΓSpecIso (.of B)).inv z)) = ψ z :=
    congrArg (fun g : CommRingCat.of B ⟶ CommRingCat.of B ↦ ψ (g z))
      (Scheme.ΓSpecIso (.of B)).inv_hom_id
  exact hcomp.symm.trans <| congrArg Subtype.val <|
    hstalk.trans <| (ConcreteCategory.comp_apply (c.stalkMap w) _ a).trans <|
    (congrArg (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom ψ))) hinv_x0).trans <|
    (ConcreteCategory.comp_apply ((Spec (.of B)).presheaf.germ ⊤ w trivial) _ _).symm.trans <|
      hgerm.trans <| (ConcreteCategory.comp_apply (Scheme.ΓSpecIso (.of B)).hom _ _).trans hB

end ValuativeLift

end AlgebraicGeometry.Scheme.Hom
