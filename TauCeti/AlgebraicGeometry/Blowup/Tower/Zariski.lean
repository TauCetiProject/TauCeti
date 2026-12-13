/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Modification
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.RingTheory.Ideal.AffineBlowup.Valuation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Zariski's lemma for divisorial valuations

Iteratively blowing up the center of a DVR `V ⊆ K(X)` yields stages (`ZariskiStage`,
`zariskiStage`) exhausting `V` (`iSup_stalkSubringOver_zariskiStage`), terminating finitely for
divisorial valuations (`zariskis_lemma`, Kollár–Mori Lemma 2.45).
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace TauCeti.Localization

namespace TauCeti.AlgebraicGeometry

universe u

section FunctionFieldSubring

variable {X Y Z : Scheme.{u}} [IsIntegral X]

/-- Morphism `Spec K(X) ⟶ Y` induced by a dominant birational `p : Y ⟶ X`. -/
noncomputable def fromBaseFunctionField [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] : Spec X.functionField ⟶ Y :=
  Spec.map (inv p.functionFieldMap) ≫ Y.fromSpecStalk (genericPoint Y)

@[reassoc (attr := simp)]
theorem fromBaseFunctionField_comp [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] :
    fromBaseFunctionField p ≫ p = X.fromSpecStalk (genericPoint X) := by
  rw [fromBaseFunctionField, Category.assoc, ← p.SpecMap_functionFieldMap_fromSpecStalk,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

@[reassoc (attr := simp)]
theorem fromBaseFunctionField_comp_hom [IrreducibleSpace Y] [IrreducibleSpace Z]
    (q : Z ⟶ Y) (p : Y ⟶ X) [IsDominant q] [IsDominant p]
    [IsIso q.functionFieldMap] [IsIso p.functionFieldMap] :
    haveI : IsDominant (q ≫ p) := inferInstance
    haveI : IsIso (q ≫ p).functionFieldMap := inferInstance
    fromBaseFunctionField (q ≫ p) ≫ q = fromBaseFunctionField p := by
  simp only [fromBaseFunctionField, Category.assoc, ← q.SpecMap_functionFieldMap_fromSpecStalk,
    ← Spec.map_comp_assoc, Scheme.Hom.functionFieldMap_comp, IsIso.inv_comp, IsIso.hom_inv_id_assoc]

/-- The canonical embedding of `𝒪_{Y,y}` into `X.functionField` along a birational `p : Y ⟶ X`. -/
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

/-- Compatibility of `stalkSubringOver` with composition along `q : Z ⟶ Y` sending `z ↦ y`. -/
theorem stalkSubringOver_le_comp [IsIntegral Y] [IsIntegral Z] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (q : Z ⟶ Y) [IsDominant q] [IsIso q.functionFieldMap]
    {z : Z} {y : Y} (hqz : q z = y) : stalkSubringOver p y ≤ stalkSubringOver (q ≫ p) z := by
  rintro _ ⟨a, rfl⟩
  let e := Y.presheaf.stalkSpecializes (specializes_of_eq hqz)
  refine ⟨q.stalkMap z (e a), ?_⟩
  have hinv_q : (inv q.functionFieldMap).hom
      (algebraMap (Z.presheaf.stalk z) Z.functionField (q.stalkMap z (e a))) =
      algebraMap (Y.presheaf.stalk y) Y.functionField a := by
    rw [← q.functionFieldMap_algebraMap_stalk z (e a),
      ← Scheme.algebraMap_stalkSpecializes (specializes_of_eq hqz) a, ← RingHom.comp_apply,
      ← CommRingCat.hom_comp, IsIso.hom_inv_id]; rfl
  simp only [stalkToBaseFunctionField_apply, Scheme.Hom.functionFieldMap_comp, IsIso.inv_comp,
    CommRingCat.hom_comp, RingHom.comp_apply, hinv_q]

section Lift

variable [IsIntegral Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]
  {V : ValuationSubring X.functionField} (l : Spec (.of V) ⟶ Y)
  (hl : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l = fromBaseFunctionField p)

include hl in
/-- Valuative lift `l : Spec V ⟶ Y` identifies the stalk map with `stalkToBaseFunctionField`. -/
theorem stalkClosedPointTo_comp_algebraMap :
    Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom (algebraMap V X.functionField) =
      CommRingCat.ofHom (stalkToBaseFunctionField p (l (closedPoint (CommRingCat.of V)))) := by
  let y : Y := l (closedPoint (CommRingCat.of V))
  refine Spec.map_injective ?_
  rw [← cancel_mono (Y.fromSpecStalk y), Spec.map_comp, Category.assoc,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl, fromBaseFunctionField,
    ← Y.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y), ← Spec.map_comp_assoc]
  congr 2

include hl in
/-- Along a valuative lift `l : Spec V ⟶ Y`, the stalk at the center maps into `V`. -/
theorem stalkSubringOver_le_of_lift :
    stalkSubringOver p (l (closedPoint (CommRingCat.of V))) ≤ V.toSubring := by
  rintro _ ⟨a, rfl⟩
  exact congrArg (fun f : Y.presheaf.stalk (l (closedPoint (CommRingCat.of V))) ⟶
    X.functionField ↦ f a) (stalkClosedPointTo_comp_algebraMap p l hl) ▸
    (Scheme.stalkClosedPointTo l a).property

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
      (stalkClosedPointTo_comp_algebraMap p l hl)
  obtain ⟨u, hu⟩ := isUnit_of_map_unit (Scheme.stalkClosedPointTo l).hom a (haV ▸ hunit)
  exact ⟨(u⁻¹ : _), (inv_eq_of_mul_eq_one_right (by rw [← map_mul, ← hu, u.mul_inv, map_one])).symm⟩

include hl in
/-- When `V` is a DVR, the center of `l : Spec V ⟶ Y` has positive Krull dimension. -/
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
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective
      (A := Y.presheaf.stalk (l (closedPoint (CommRingCat.of V)))) (p.functionFieldMap.hom x)
    obtain ⟨c, hc⟩ := hfield.mul_inv_cancel (nonZeroDivisors.ne_zero hb)
    have hb0 : algebraMap (Y.presheaf.stalk (l (closedPoint (CommRingCat.of V))))
        Y.functionField b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)
    have hac : algebraMap (Y.presheaf.stalk (l (closedPoint (CommRingCat.of V))))
        Y.functionField (a * c) = p.functionFieldMap.hom x := by
      rw [← hab, eq_div_iff hb0, ← map_mul, mul_assoc, mul_comm c b, hc, mul_one]
    refine ⟨a * c, ?_⟩
    rw [stalkToBaseFunctionField_apply, hac, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
      IsIso.hom_inv_id, CommRingCat.hom_id, RingHom.id_apply]
  exact IsDiscreteValuationRing.not_isField V <|
    (eq_top_iff.mpr fun x _ ↦ stalkSubringOver_le_of_lift p l hl (hsurj.symm ▸ trivial) :
      V = ⊤) ▸ Field.toIsField (⊤ : ValuationSubring X.functionField)

end Lift

end FunctionFieldSubring

/-- A stage `n` of the Zariski center-blowup tower over `X` for `V ⊆ K(X)`. -/
structure ZariskiStage (X : Scheme.{u}) [IsIntegral X] (V : ValuationSubring X.functionField)
    (n : ℕ) where
  /-- The scheme at stage `n`. -/
  scheme : Scheme.{u}
  [isIntegral : IsIntegral scheme]
  [isLocallyNoetherian : IsLocallyNoetherian scheme]
  /-- The blowup tower of length `n` from `scheme` down to `X`. -/
  tower : BlowupTower X n scheme
  [isModification : IsModification tower.toBase]
  /-- The valuative lift `Spec V ⟶ scheme`. -/
  lift : Spec (.of V) ⟶ scheme
  /-- Compatibility of `lift` with the generic point map `fromBaseFunctionField`. -/
  lift_fromBase :
    Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ lift =
      fromBaseFunctionField tower.toBase

attribute [instance] ZariskiStage.isIntegral ZariskiStage.isLocallyNoetherian
  ZariskiStage.isModification

namespace ZariskiStage

variable {X : Scheme.{u}} [IsIntegral X] {V : ValuationSubring X.functionField} {n : ℕ}

/-- The center of `V` at stage `S`: the image of the closed point of `Spec V`. -/
@[expose] noncomputable def center (S : ZariskiStage X V n) : S.scheme :=
  S.lift (closedPoint (CommRingCat.of V))

/-- The vanishing ideal sheaf of the closure of the center at stage `S`. -/
@[expose] noncomputable def centerIdeal (S : ZariskiStage X V n) : S.scheme.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {S.center}, isClosed_closure⟩

lemma centerIdeal_support_ne_top [IsDiscreteValuationRing V] (S : ZariskiStage X V n) :
    S.centerIdeal.support ≠ ⊤ :=
  Scheme.IdealSheafData.support_vanishingIdeal_closure_singleton_ne_top
    (ringKrullDim_pos_of_lift S.tower.toBase S.lift S.lift_fromBase)

end ZariskiStage

section BlowupStep

variable {X : Scheme.{u}} [IsIntegral X] {V : ValuationSubring X.functionField}

private theorem exists_ideal_ne_bot_of_lift [IsDiscreteValuationRing V] {n : ℕ}
    (S : ZariskiStage X V n) {U : S.scheme.Opens} (hU : IsAffineOpen U) (hyU : S.center ∈ U)
    (φ : Γ(S.scheme, U) →+* V)
    (hcoe : ∀ r, (φ r : X.functionField) = stalkToBaseFunctionField S.tower.toBase S.center
      (S.scheme.presheaf.germ U S.center hyU r)) :
    ∃ a ∈ S.centerIdeal.ideal ⟨U, hU⟩, φ a ≠ 0 := by
  have hJ : S.centerIdeal.ideal ⟨U, hU⟩ = (hU.primeIdealOf ⟨S.center, hyU⟩).asIdeal :=
    Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal S.center ⟨U, hU⟩ hyU
  have hne_bot : S.centerIdeal.ideal ⟨U, hU⟩ ≠ ⊥ := fun hbot ↦ by
    have hdim : 0 < ringKrullDim (S.scheme.presheaf.stalk S.center) :=
      ringKrullDim_pos_of_lift S.tower.toBase S.lift S.lift_fromBase
    let _ := (S.scheme.presheaf.germ U S.center hyU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨S.center, hyU⟩
    have hmax : maximalIdeal (S.scheme.presheaf.stalk S.center) = ⊥ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨S.center, hyU⟩).asIdeal,
        ← hJ, hbot, Ideal.map_bot]
    have hfield : IsField (S.scheme.presheaf.stalk S.center) := ⟨⟨0, 1, zero_ne_one⟩, mul_comm,
      fun {x} hx ↦ (notMem_maximalIdeal.mp (by rw [hmax]; exact hx)).exists_right_inv⟩
    rw [ringKrullDim_eq_zero_of_isField hfield] at hdim
    exact lt_irrefl 0 hdim
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨a, haJ, fun h ↦ ha0 ?_⟩
  have : Nonempty U := ⟨⟨S.center, hyU⟩⟩
  refine S.scheme.germToFunctionField_injective U ?_
  rw [← S.scheme.algebraMap_germ_eq_germToFunctionField hyU,
    ← S.scheme.algebraMap_germ_eq_germToFunctionField hyU]
  exact congrArg (algebraMap (S.scheme.presheaf.stalk S.center) S.scheme.functionField) <|
    (stalkToBaseFunctionField_injective S.tower.toBase S.center)
      (by rw [← hcoe, ← hcoe, h, map_zero])

private theorem exists_affineOpen_mem_and_fg_ideal [IsDiscreteValuationRing V] {n : ℕ}
    (S : ZariskiStage X V n) :
    ∃ (U : S.scheme.Opens) (hU : IsAffineOpen U) (hyU : S.center ∈ U) (φ : Γ(S.scheme, U) →+* V),
      Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = S.lift ∧
      (∀ r, (φ r : X.functionField) = stalkToBaseFunctionField S.tower.toBase S.center
        (S.scheme.presheaf.germ U S.center hyU r)) ∧
      (S.centerIdeal.ideal ⟨U, hU⟩).FG ∧ (∃ a ∈ S.centerIdeal.ideal ⟨U, hU⟩, φ a ≠ 0) ∧
      ∀ r, r ∈ S.centerIdeal.ideal ⟨U, hU⟩ ↔ ¬ IsUnit (φ r) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := S.center) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨S.center, hyU⟩⟩
  let y : S.scheme := S.lift (closedPoint (CommRingCat.of V))
  have hyU' : y ∈ U := hyU
  let φ : Γ(S.scheme, U) →+* V :=
    (S.scheme.presheaf.germ U y hyU' ≫ Scheme.stalkClosedPointTo S.lift).hom
  have hspec : Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = S.lift := by
    rw [CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, ← IsAffineOpen.fromSpecStalk,
      hU.fromSpecStalk_eq_fromSpecStalk hyU', Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hcoe (r : Γ(S.scheme, U)) : (φ r : X.functionField) =
      stalkToBaseFunctionField S.tower.toBase S.center (S.scheme.presheaf.germ U S.center hyU r) :=
    congrArg (fun f : S.scheme.presheaf.stalk S.center ⟶ X.functionField ↦ f _)
      (stalkClosedPointTo_comp_algebraMap S.tower.toBase S.lift S.lift_fromBase)
  have hcomap : (maximalIdeal V).comap φ = S.centerIdeal.ideal ⟨U, hU⟩ := by
    let _ := (S.scheme.presheaf.germ U y hyU').hom.toAlgebra
    have := hU.isLocalization_stalk ⟨y, hyU'⟩
    have hci : S.centerIdeal.ideal ⟨U, hU⟩ = (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {y}, isClosed_closure⟩).ideal ⟨U, hU⟩ := rfl
    rw [hci, Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal y ⟨U, hU⟩ hyU',
      ← IsLocalization.AtPrime.under_maximalIdeal (S.scheme.presheaf.stalk y)
        (hU.primeIdealOf ⟨y, hyU'⟩).asIdeal]
    ext r
    simp [φ, Ideal.under_def, mem_maximalIdeal, mem_nonunits_iff, RingHom.algebraMap_toAlgebra]
  refine ⟨U, hU, hyU, φ, hspec, hcoe, (IsLocallyNoetherian.component_noetherian ⟨U, hU⟩).noetherian
      (S.centerIdeal.ideal ⟨U, hU⟩), exists_ideal_ne_bot_of_lift S hU hyU φ hcoe, fun r ↦ ?_⟩
  rw [← hcomap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]

private theorem coe_algHom_mem_stalkSubringOver_of_specMap_comp {Y' : Scheme.{u}} [IsIntegral Y']
    (p' : Y' ⟶ X) [IsDominant p'] [IsIso p'.functionFieldMap] {B : Type u} [CommRing B]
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
    (stalkClosedPointTo_comp_algebraMap p' (Spec.map (CommRingCat.ofHom ψ) ≫ c) hl')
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

private theorem specMap_comp_blowupChartLift_eq_fromBase {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]
    (l : Spec (.of V) ⟶ Y)
    (hl : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l = fromBaseFunctionField p)
    {U : Y.Opens} (hU : IsAffineOpen U) {I : Y.IdealSheafData} (hI : I.support ≠ ⊤)
    {a₀ : Γ(Y, U)} (ha₀ : a₀ ∈ I.ideal ⟨U, hU⟩) {S : Type u} [CommRing S] [Algebra Γ(Y, U) S]
    [IsLocalization.Away a₀ S] (ψ : (I.ideal ⟨U, hU⟩).affineBlowup a₀ S →+* V) (φ : Γ(Y, U) →+* V)
    (hψφ : ∀ r, ψ (algebraMap Γ(Y, U) _ r) = φ r)
    (hspec : Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = l) :
    let m : Spec (.of V) ⟶ I.blowup :=
      Spec.map (CommRingCat.ofHom ψ) ≫ affineBlowupι S ha₀ ≫ I.blowupChart hU
    have : IsIntegral I.blowup := I.isIntegral_blowup hI
    have : IsModification I.blowupToBase :=
      Scheme.IdealSheafData.isModification_blowupToBase_of_irreducibleSpace (X := Y) (I := I) hI
    m ≫ I.blowupToBase = l ∧
      Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ m =
        fromBaseFunctionField (I.blowupToBase ≫ p) := by
  intro m _ _
  have hm_base : m ≫ I.blowupToBase = l := by
    dsimp [m]
    have hcomp : CommRingCat.ofHom (algebraMap Γ(Y, U) _) ≫ CommRingCat.ofHom ψ =
        CommRingCat.ofHom φ := CommRingCat.hom_ext (RingHom.ext hψφ)
    rw [Category.assoc, Category.assoc, I.blowupChart_blowupToBase hU,
      affineBlowupι_toSpecCoeff_assoc, ← Spec.map_comp_assoc, hcomp, hspec]
  refine ⟨hm_base, ?_⟩
  let U₀ : Y.Opens := I.support.compl
  have hgen : genericPoint Y ∉ I.support := fun hg ↦ hI <| eq_top_iff.mpr fun z _ ↦
    I.support.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hg) (by simp)
  have hrange : Set.range (fromBaseFunctionField p) ⊆ Set.range U₀.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; rw [fromBaseFunctionField, Scheme.Hom.comp_apply]
    have hmem : Y.fromSpecStalk (genericPoint Y) (Spec.map (inv p.functionFieldMap) x) ∈
        Set.range (Y.fromSpecStalk (genericPoint Y)) := ⟨_, rfl⟩
    rwa [eq_genericPoint_of_mem_range_fromSpecStalk hmem]
  let g : Spec X.functionField ⟶ U₀ := IsOpenImmersion.lift U₀.ι (fromBaseFunctionField p) hrange
  have hg : g ≫ U₀.ι = fromBaseFunctionField p := IsOpenImmersion.lift_fac _ _ _
  exact (I.eq_comp_inv_blowupToBase_restrict_compl_support _ g (by
      rw [Category.assoc, hm_base, hl, hg])).trans
    (I.eq_comp_inv_blowupToBase_restrict_compl_support _ g (by
      rw [fromBaseFunctionField_comp_hom, hg])).symm

private theorem exists_div_mem_stalkSubringOver_aux {n : ℕ} (S : ZariskiStage X V n)
    {U : S.scheme.Opens} (hU : IsAffineOpen U) (hyU : S.center ∈ U) (φ : Γ(S.scheme, U) →+* V)
    (hcoe : ∀ r, (φ r : X.functionField) = stalkToBaseFunctionField S.tower.toBase S.center
      (S.scheme.presheaf.germ U S.center hyU r))
    (hiff : ∀ r, r ∈ S.centerIdeal.ideal ⟨U, hU⟩ ↔ ¬ IsUnit (φ r))
    {Y' : Scheme.{u}} [IsIntegral Y'] (q : Y' ⟶ S.scheme) [IsDominant q]
    [IsIso q.functionFieldMap] (l' : Spec (.of V) ⟶ Y') (hl'_base : l' ≫ q = S.lift)
    {a₀ : Γ(S.scheme, U)} (ha₀_ne : φ a₀ ≠ 0)
    (hdiv_img : ∀ x ∈ S.centerIdeal.ideal ⟨U, hU⟩, ((φ x : V) : X.functionField) /
      (φ a₀ : X.functionField) ∈ stalkSubringOver (q ≫ S.tower.toBase)
        (l' (closedPoint (CommRingCat.of V))))
    (b : X.functionField) (hb : b ∈ stalkSubringOver S.tower.toBase S.center)
    (hb_nu : ¬ IsUnit (⟨b, stalkSubringOver_le_of_lift S.tower.toBase S.lift
      S.lift_fromBase hb⟩ : V)) :
    b / (φ a₀ : X.functionField) ∈
      stalkSubringOver (q ≫ S.tower.toBase) (l' (closedPoint (CommRingCat.of V))) := by
  obtain ⟨g, rfl⟩ := hb
  let _ := (S.scheme.presheaf.germ U S.center hyU).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨S.center, hyU⟩
  obtain ⟨⟨x, ⟨s, hs⟩⟩, hgs⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨S.center, hyU⟩).asIdeal.primeCompl g
  have hsJ : s ∉ S.centerIdeal.ideal ⟨U, hU⟩ := by
    rw [ZariskiStage.centerIdeal,
      Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal S.center ⟨U, hU⟩ hyU]; exact hs
  have hs_unit : IsUnit (φ s) := by_contra fun h ↦ hsJ ((hiff s).mpr h)
  have hmul : stalkToBaseFunctionField S.tower.toBase S.center g * (φ s : X.functionField) =
      (φ x : X.functionField) := by
    have hgs' : g * S.scheme.presheaf.germ U S.center hyU s =
        S.scheme.presheaf.germ U S.center hyU x := hgs
    rw [hcoe s, hcoe x, ← map_mul, hgs']
  have hx_nu : ¬ IsUnit (φ x) := fun hxu ↦ hb_nu <| isUnit_of_mul_isUnit_left
    ((Subtype.ext hmul : (⟨stalkToBaseFunctionField S.tower.toBase S.center g,
      stalkSubringOver_le_of_lift S.tower.toBase S.lift S.lift_fromBase ⟨g, rfl⟩⟩ : V) *
      φ s = φ x) ▸ hxu)
  have hqz : q (l' (closedPoint (CommRingCat.of V))) = S.center :=
    congrArg (fun f : Spec (.of V) ⟶ S.scheme ↦ f (closedPoint (CommRingCat.of V))) hl'_base
  have hs_inv := stalkSubringOver_le_comp S.tower.toBase q hqz
    (inv_mem_stalkSubringOver_of_isUnit S.tower.toBase S.lift S.lift_fromBase
      ⟨_, (hcoe s).symm⟩ hs_unit)
  have ht0 : (φ a₀ : X.functionField) ≠ 0 := fun h ↦ ha₀_ne (Subtype.ext h)
  have hs0 : (φ s : X.functionField) ≠ 0 := fun h ↦ hs_unit.ne_zero (Subtype.ext h)
  have hdiv : stalkToBaseFunctionField S.tower.toBase S.center g / (φ a₀ : X.functionField) =
      ((φ x : X.functionField) / (φ a₀ : X.functionField)) * (φ s : X.functionField)⁻¹ := by
    rw [← hmul]; field_simp [hs0, ht0]
  exact hdiv ▸ Subring.mul_mem _ (hdiv_img x ((hiff x).mpr hx_nu)) hs_inv

end BlowupStep

section ZariskiSequence

namespace ZariskiStage

variable {X : Scheme.{u}} [IsIntegral X] {V : ValuationSubring X.functionField} {n : ℕ}

private theorem exists_next_with_spec [IsDiscreteValuationRing V] (S : ZariskiStage X V n) :
    ∃ (S' : ZariskiStage X V (n + 1)) (h : S'.scheme = S.centerIdeal.blowup),
      (h ▸ S'.tower : BlowupTower X (n + 1) S.centerIdeal.blowup) = S.tower.snoc S.centerIdeal ∧
      S'.lift ≫ eqToHom h ≫ S.centerIdeal.blowupToBase = S.lift ∧
      stalkSubringOver S.tower.toBase S.center ≤ stalkSubringOver S'.tower.toBase S'.center ∧
      ∃ (t : X.functionField) (ht : t ∈ stalkSubringOver S.tower.toBase S.center),
        t ≠ 0 ∧ ¬ IsUnit (⟨t, stalkSubringOver_le_of_lift S.tower.toBase S.lift
          S.lift_fromBase ht⟩ : V) ∧
        ∀ b (hb : b ∈ stalkSubringOver S.tower.toBase S.center),
          ¬ IsUnit (⟨b, stalkSubringOver_le_of_lift S.tower.toBase S.lift S.lift_fromBase hb⟩ :
            V) → b / t ∈ stalkSubringOver S'.tower.toBase S'.center := by
  let hI := S.centerIdeal_support_ne_top
  have : IsIntegral S.centerIdeal.blowup := S.centerIdeal.isIntegral_blowup hI
  have : IsLocallyNoetherian S.centerIdeal.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian S.centerIdeal.blowupToBase
  have : IsModification S.centerIdeal.blowupToBase :=
    Scheme.IdealSheafData.isModification_blowupToBase_of_irreducibleSpace (I := S.centerIdeal) hI
  have : IsModification (S.tower.snoc S.centerIdeal).toBase :=
    S.tower.toBase_snoc _ ▸ IsModification.comp _ _
  obtain ⟨U, hU, hyU, φ, hspec, hcoe, hfg, hnonzero, hiff⟩ := exists_affineOpen_mem_and_fg_ideal S
  obtain ⟨a₀, ha₀, ha₀_ne, hdvd⟩ := Ideal.exists_mem_forall_dvd_map_of_fg φ hfg hnonzero
  let _ : Algebra Γ(S.scheme, U) V := φ.toAlgebra
  let R := Localization.Away a₀
  let ψ := Ideal.affineBlowupToValuation (A := Γ(S.scheme, U)) (V := V) R ha₀_ne hdvd
  let c := affineBlowupι R ha₀ ≫ S.centerIdeal.blowupChart hU
  let m : Spec (.of V) ⟶ S.centerIdeal.blowup := Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ c
  obtain ⟨hm_base, hm_from⟩ := specMap_comp_blowupChartLift_eq_fromBase S.tower.toBase S.lift
    S.lift_fromBase hU hI ha₀ ψ.toRingHom φ ψ.commutes hspec
  let S' : ZariskiStage X V (n + 1) :=
    { scheme := S.centerIdeal.blowup, tower := S.tower.snoc S.centerIdeal, lift := m,
      lift_fromBase := by simpa only [BlowupTower.toBase_snoc] using hm_from }
  have hqz : S.centerIdeal.blowupToBase S'.center = S.center :=
    congrArg (fun g : Spec (.of V) ⟶ S.scheme ↦ g (closedPoint (CommRingCat.of V))) hm_base
  have hle : stalkSubringOver S.tower.toBase S.center ≤
      stalkSubringOver S'.tower.toBase S'.center := by
    simpa only [S', BlowupTower.toBase_snoc] using
      stalkSubringOver_le_comp S.tower.toBase S.centerIdeal.blowupToBase hqz
  have hdiv_img (x : Γ(S.scheme, U)) (hxJ : x ∈ S.centerIdeal.ideal ⟨U, hU⟩) :
      ((φ x : V) : X.functionField) / (φ a₀ : X.functionField) ∈
        stalkSubringOver S'.tower.toBase S'.center := by
    have hcoe_alg : (ψ ⟨divBy x a₀, Ideal.divBy_mem_affineBlowup hxJ⟩ : V) =
        ψ.toRingHom ⟨divBy x a₀, Ideal.divBy_mem_affineBlowup hxJ⟩ := rfl
    rw [← RingHom.algebraMap_toAlgebra φ,
      ← Ideal.coe_affineBlowupToValuation_divBy R ha₀_ne hdvd hxJ, hcoe_alg]
    simpa only [S', BlowupTower.toBase_snoc, center, m] using
      coe_algHom_mem_stalkSubringOver_of_specMap_comp
        (S.centerIdeal.blowupToBase ≫ S.tower.toBase) c ψ.toRingHom hm_from
        ⟨divBy x a₀, Ideal.divBy_mem_affineBlowup hxJ⟩
  refine ⟨S', rfl, rfl, ?_, hle, (φ a₀ : X.functionField), ⟨_, (hcoe a₀).symm⟩,
    fun h ↦ ha₀_ne (Subtype.ext h), (hiff a₀).mp ha₀, ?_⟩
  · simpa only [S', eqToHom_refl, Category.id_comp] using hm_base
  · simpa only [S', BlowupTower.toBase_snoc, center] using
      exists_div_mem_stalkSubringOver_aux S hU hyU φ hcoe hiff S.centerIdeal.blowupToBase m
        hm_base ha₀_ne (by simpa only [S', BlowupTower.toBase_snoc, center] using hdiv_img)

/-- Advance one step in the Zariski center-blowup tower by blowing up `S.centerIdeal`. -/
noncomputable def next [IsDiscreteValuationRing V] (S : ZariskiStage X V n) :
    ZariskiStage X V (n + 1) :=
  (exists_next_with_spec S).choose

@[simp]
theorem next_scheme [IsDiscreteValuationRing V] (S : ZariskiStage X V n) :
    S.next.scheme = S.centerIdeal.blowup :=
  (exists_next_with_spec S).choose_spec.choose

/-- The successor tower is obtained by appending the blowup of the current center. -/
theorem next_tower [IsDiscreteValuationRing V] (S : ZariskiStage X V n) :
    (S.next_scheme ▸ S.next.tower : BlowupTower X (n + 1) S.centerIdeal.blowup) =
      S.tower.snoc S.centerIdeal :=
  (exists_next_with_spec S).choose_spec.choose_spec.1

/-- The successor lift projects to the current lift under the blowup projection. -/
theorem next_lift_comp [IsDiscreteValuationRing V] (S : ZariskiStage X V n) :
    S.next.lift ≫ eqToHom S.next_scheme ≫ S.centerIdeal.blowupToBase = S.lift :=
  (exists_next_with_spec S).choose_spec.choose_spec.2.1

/-- Monotonicity of `stalkSubringOver` from stage `S` to `S.next`. -/
theorem stalkSubringOver_le_next [IsDiscreteValuationRing V] (S : ZariskiStage X V n) :
    stalkSubringOver S.tower.toBase S.center ≤ stalkSubringOver S.next.tower.toBase S.next.center :=
  (exists_next_with_spec S).choose_spec.choose_spec.2.2.1

/-- **Blowup division property.** Each step `S ↦ S.next` yields a nonzero nonunit
`t ∈ stalkSubringOver S.tower.toBase S.center` dividing all nonunits inside `S.next`. -/
theorem exists_div_mem_stalkSubringOver_next [IsDiscreteValuationRing V] (S : ZariskiStage X V n) :
    ∃ (t : X.functionField) (ht : t ∈ stalkSubringOver S.tower.toBase S.center),
      t ≠ 0 ∧ ¬ IsUnit (⟨t, stalkSubringOver_le_of_lift S.tower.toBase S.lift S.lift_fromBase
        ht⟩ : V) ∧
      ∀ b (hb : b ∈ stalkSubringOver S.tower.toBase S.center),
        ¬ IsUnit (⟨b, stalkSubringOver_le_of_lift S.tower.toBase S.lift S.lift_fromBase
          hb⟩ : V) → b / t ∈ stalkSubringOver S.next.tower.toBase S.next.center :=
  (exists_next_with_spec S).choose_spec.choose_spec.2.2.2

end ZariskiStage

/-- The Zariski sequence of center blowups starting from `(X, l₀)`. -/
noncomputable def zariskiStage (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (V : ValuationSubring X.functionField) [IsDiscreteValuationRing V]
    (l₀ : Spec (.of V) ⟶ X)
    (hl₀ : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l₀ =
      fromBaseFunctionField (𝟙 X)) : (n : ℕ) → ZariskiStage X V n
  | 0 =>
    haveI : IsModification (BlowupTower.nil (X := X)).toBase :=
      (BlowupTower.toBase_nil (X := X)).symm ▸ IsModification.of_isIso (𝟙 X)
    { scheme := X, tower := BlowupTower.nil, lift := l₀,
      lift_fromBase := by simpa only [BlowupTower.toBase_nil] using hl₀ }
  | n + 1 => (zariskiStage X V l₀ hl₀ n).next

section ZariskiTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {V : ValuationSubring X.functionField} [IsDiscreteValuationRing V]
  (l₀ : Spec (.of V) ⟶ X)
  (hl₀ : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l₀ =
    fromBaseFunctionField (𝟙 X))

/-- Monotonicity of the center local rings along the Zariski blowup tower. -/
theorem stalkSubringOver_zariskiStage_mono :
    Monotone (fun n : ℕ ↦
      stalkSubringOver (zariskiStage X V l₀ hl₀ n).tower.toBase
        (zariskiStage X V l₀ hl₀ n).center) :=
  monotone_nat_of_le_succ fun n ↦ (zariskiStage X V l₀ hl₀ n).stalkSubringOver_le_next

private theorem hfrac_zariskiStage : ∀ x ∈ V,
    ∃ a ∈ stalkSubringOver (zariskiStage X V l₀ hl₀ 0).tower.toBase
      (zariskiStage X V l₀ hl₀ 0).center,
    ∃ b ∈ stalkSubringOver (zariskiStage X V l₀ hl₀ 0).tower.toBase
      (zariskiStage X V l₀ hl₀ 0).center, b ≠ 0 ∧ x = a / b := by
  intro x _
  obtain ⟨a, b, hb, hab⟩ :=
    IsFractionRing.div_surjective (A := X.presheaf.stalk (l₀ (closedPoint (CommRingCat.of V)))) x
  refine ⟨stalkToBaseFunctionField (𝟙 X) (l₀ (closedPoint (CommRingCat.of V))) a, ⟨a, ?_⟩,
    stalkToBaseFunctionField (𝟙 X) (l₀ (closedPoint (CommRingCat.of V))) b, ⟨b, ?_⟩, ?_, ?_⟩
  · simp only [zariskiStage, BlowupTower.toBase_nil, ZariskiStage.center]; rfl
  · simp only [zariskiStage, BlowupTower.toBase_nil, ZariskiStage.center]; rfl
  · exact fun h ↦ nonZeroDivisors.ne_zero hb
      ((stalkToBaseFunctionField_injective (𝟙 X) _) (h.trans (map_zero _).symm))
  · simp only [stalkToBaseFunctionField_apply, Scheme.Hom.functionFieldMap_id, IsIso.inv_id,
      CommRingCat.hom_id, RingHom.id_apply, hab]

/-- **Zariski blowup chain exhaustion.** The union of center local rings along the tower is `V`. -/
theorem iSup_stalkSubringOver_zariskiStage :
    ⨆ n, stalkSubringOver (zariskiStage X V l₀ hl₀ n).tower.toBase
        (zariskiStage X V l₀ hl₀ n).center =
      V.toSubring :=
  ValuationSubring.iSup_eq_toSubring_of_blowup_chain V _
    (stalkSubringOver_zariskiStage_mono l₀ hl₀)
    (fun n ↦ stalkSubringOver_le_of_lift _ _ (zariskiStage X V l₀ hl₀ n).lift_fromBase)
    (hfrac_zariskiStage l₀ hl₀)
    (fun n _ hx hunit ↦
      inv_mem_stalkSubringOver_of_isUnit _ _ (zariskiStage X V l₀ hl₀ n).lift_fromBase hx hunit)
    fun n ↦ (zariskiStage X V l₀ hl₀ n).exists_div_mem_stalkSubringOver_next

end ZariskiTower

end ZariskiSequence

section ZariskisLemma

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f] [IsIso f.functionFieldMap]

/-- The discrete valuation subring of `X.functionField` attached to a DVR stalk `η : Y`. -/
noncomputable def divisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] : ValuationSubring X.functionField :=
  ((IsDiscreteValuationRing.maximalIdeal (Y.presheaf.stalk η)).valuation
    Y.functionField).valuationSubring.comap f.functionFieldMap.hom

/-- The canonical ring isomorphism `Y.presheaf.stalk η ≃+* divisorialValuationSubring f η`. -/
noncomputable def stalkEquivDivisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    Y.presheaf.stalk η ≃+* divisorialValuationSubring f η :=
  IsDiscreteValuationRing.equivValuationSubring.trans
    ((asIso f.functionFieldMap).commRingCatIsoToRingEquiv.restrict _ _
      (fun _ ↦ ValuationSubring.mem_comap)).symm

@[simp]
theorem coe_stalkEquivDivisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] (a : Y.presheaf.stalk η) :
    (stalkEquivDivisorialValuationSubring f η a : X.functionField) =
      (inv f.functionFieldMap).hom (algebraMap (Y.presheaf.stalk η) Y.functionField a) := by
  rw [stalkEquivDivisorialValuationSubring]; rfl

instance isDiscreteValuationRing_divisorialValuationSubring (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    IsDiscreteValuationRing (divisorialValuationSubring f η) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (stalkEquivDivisorialValuationSubring f η)

/-- The canonical initial morphism `Spec (divisorialValuationSubring f η) ⟶ X`. -/
noncomputable def divisorialCenterLift (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    Spec (.of (divisorialValuationSubring f η)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (stalkEquivDivisorialValuationSubring f η).toRingHom) ≫
    Y.fromSpecStalk η ≫ f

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
    IsIso.hom_inv_id, Spec.map_id, ← fromBaseFunctionField_comp (𝟙 X), Category.comp_id]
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

private lemma functionFieldMap_germToFunctionField_inv {W : Y.Opens} [Nonempty W] (r : Γ(Y, W)) :
    f.functionFieldMap.hom ((Y.germToFunctionField W ≫ inv f.functionFieldMap).hom r) =
      Y.germToFunctionField W r :=
  congrArg (fun g : Γ(Y, W) ⟶ Y.functionField ↦ g r) (by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] :
      (Y.germToFunctionField W ≫ inv f.functionFieldMap) ≫ f.functionFieldMap =
        Y.germToFunctionField W)

private theorem exists_finset_closure_le_of_finiteType [LocallyOfFiniteType f] {η : Y}
    {U : X.Opens} (hU : IsAffineOpen U) (hηU : f η ∈ U) {W : Y.Opens} (hW : IsAffineOpen W)
    (hηW : η ∈ W) (hWU : W ≤ f ⁻¹ᵁ U) (V : ValuationSubring X.functionField) :
    have : Nonempty U := ⟨⟨f η, hηU⟩⟩
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    let ιW : Γ(Y, W) →+* X.functionField := (Y.germToFunctionField W ≫ inv f.functionFieldMap).hom
    (∀ r, ιW r ∈ V) → ∃ s' : Finset X.functionField, (s' : Set X.functionField) ⊆ V ∧
      ιW.range ≤ Subring.closure
        ((stalkSubringOver (𝟙 X) (f η) : Set X.functionField) ∪ (s' : Set X.functionField)) := by
  classical
  intro _ _ _ ιW hB_le
  let _ := (f.appLE U W hWU).hom.toAlgebra
  obtain ⟨s, hs⟩ := (f.finiteType_appLE hU hW hWU).out
  refine ⟨s.image ιW, fun x hx ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨g, _, rfl⟩ := hx; exact hB_le g
  · rintro _ ⟨y, rfl⟩
    have hy' : y ∈ Algebra.adjoin Γ(X, U) (s : Set Γ(Y, W)) := hs ▸ Algebra.mem_top
    induction hy' using Algebra.adjoin_induction with
    | mem g hg =>
      exact Subring.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ιW hg)))
    | algebraMap r =>
      refine Subring.subset_closure (Or.inl ⟨X.presheaf.germ U (f η) hηU r, ?_⟩)
      have hgerm : ιW (algebraMap Γ(X, U) Γ(Y, W) r) = X.germToFunctionField U r := by
        simpa [ιW, RingHom.algebraMap_toAlgebra] using
          congrArg (fun h : Γ(X, U) ⟶ X.functionField ↦ h r)
            (by rw [reassoc_of% (f.appLE_germToFunctionField U W hWU), IsIso.hom_inv_id,
              Category.comp_id] :
              f.appLE U W hWU ≫ Y.germToFunctionField W ≫ inv f.functionFieldMap =
                X.germToFunctionField U)
      simp [hgerm, X.algebraMap_germ_eq_germToFunctionField hηU]
    | add _ _ _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

private theorem exists_div_mem_range_of_isAffineOpen {η : Y}
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {W : Y.Opens} (hW : IsAffineOpen W)
    (hηW : η ∈ W) :
    let V := divisorialValuationSubring f η
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    let ιW : Γ(Y, W) →+* X.functionField := (Y.germToFunctionField W ≫ inv f.functionFieldMap).hom
    ∀ (hB_le : ιW.range ≤ V.toSubring), ∀ x ∈ V, ∃ b ∈ ιW.range,
      ∃ (t : X.functionField) (ht : t ∈ ιW.range), IsUnit (⟨t, hB_le ht⟩ : V) ∧ x = b / t := by
  intro V _ _ ιW hB_le x hx
  obtain ⟨a, ha⟩ := (IsDiscreteValuationRing.equivValuationSubring
    (A := Y.presheaf.stalk η) (K := Y.functionField)).surjective ⟨f.functionFieldMap.hom x, hx⟩
  let _ := (Y.presheaf.germ W η hηW).hom.toAlgebra; have := hW.isLocalization_stalk ⟨η, hηW⟩
  obtain ⟨⟨num, ⟨den, hden⟩⟩, hnum⟩ :=
    IsLocalization.surj (hW.primeIdealOf ⟨η, hηW⟩).asIdeal.primeCompl a
  have hden_unit := IsLocalization.map_units (Y.presheaf.stalk η) ⟨den, hden⟩
  have hden_u : IsUnit (Y.presheaf.germ W η hηW den) := by
    simpa only [RingHom.algebraMap_toAlgebra (Y.presheaf.germ W η hηW).hom] using hden_unit
  have hV_unit : IsUnit (⟨ιW den, hB_le ⟨den, rfl⟩⟩ : V) := by
    convert hden_u.map (stalkEquivDivisorialValuationSubring f η).toRingHom using 1
    exact Subtype.ext <| by
      dsimp only [ιW, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [coe_stalkEquivDivisorialValuationSubring, Y.algebraMap_germ_eq_germToFunctionField hηW]
      rfl
  refine ⟨ιW num, ⟨num, rfl⟩, ιW den, ⟨den, rfl⟩, hV_unit, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso f.functionFieldMap).injective
  have hden0 : Y.germToFunctionField W den ≠ 0 := by
    have h1 := (map_ne_zero_iff (algebraMap (Y.presheaf.stalk η) Y.functionField)
      (IsFractionRing.injective _ _)).mpr hden_u.ne_zero
    rwa [Y.algebraMap_germ_eq_germToFunctionField hηW] at h1
  have hinv (r : Γ(Y, W)) := functionFieldMap_germToFunctionField_inv f r
  have ha_eq : algebraMap (Y.presheaf.stalk η) Y.functionField a = f.functionFieldMap.hom x :=
    congrArg Subtype.val ha
  have hnum' : a * Y.presheaf.germ W η hηW den = Y.presheaf.germ W η hηW num := hnum
  rw [map_div₀, hinv, hinv, ← ha_eq, eq_div_iff hden0,
    ← Y.algebraMap_germ_eq_germToFunctionField hηW,
    ← Y.algebraMap_germ_eq_germToFunctionField hηW, ← map_mul, hnum']

private theorem exists_zariskiStage_stalkSubringOver_eq [IsLocallyNoetherian X]
    [LocallyOfFiniteType f] (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    let V := divisorialValuationSubring f η
    let l₀ := divisorialCenterLift f η; let hl₀ := divisorialCenterLift_fromBase f η
    ∃ n, stalkSubringOver (zariskiStage X V l₀ hl₀ n).tower.toBase
      (zariskiStage X V l₀ hl₀ n).center = V.toSubring := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  intro V l₀ hl₀
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset (x := f η) (U := ⊤) trivial
  obtain ⟨W, hW, hηW, hWU⟩ := exists_isAffineOpen_mem_and_subset (x := η) (U := f ⁻¹ᵁ U) hηU
  have : Nonempty W := ⟨⟨η, hηW⟩⟩; have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let ιW : Γ(Y, W) →+* X.functionField := (Y.germToFunctionField W ≫ inv f.functionFieldMap).hom
  have hB_le_fun (r : Γ(Y, W)) : ιW r ∈ V := by
    dsimp only [V, divisorialValuationSubring]; rw [ValuationSubring.mem_comap]
    rw [functionFieldMap_germToFunctionField_inv f r,
      ← Y.algebraMap_germ_eq_germToFunctionField hηW]
    exact (IsDiscreteValuationRing.equivValuationSubring (K := Y.functionField) _).property
  have hle0 : stalkSubringOver (𝟙 X) (f η) ≤ stalkSubringOver
      (zariskiStage X V l₀ hl₀ 0).tower.toBase (zariskiStage X V l₀ hl₀ 0).center := by
    have hqz : (zariskiStage X V l₀ hl₀ 0).tower.toBase (zariskiStage X V l₀ hl₀ 0).center =
        f η := by
      dsimp only [V, l₀]; rw [zariskiStage, BlowupTower.toBase_nil, ZariskiStage.center,
        divisorialCenterLift_closedPoint]; rfl
    simpa only [Category.comp_id] using
      stalkSubringOver_le_comp (𝟙 X) (zariskiStage X V l₀ hl₀ 0).tower.toBase hqz
  obtain ⟨s, hsV, hsB⟩ := exists_finset_closure_le_of_finiteType f hU hηU hW hηW hWU V hB_le_fun
  exact ValuationSubring.exists_eq_toSubring_of_blowup_chain V _
    (stalkSubringOver_zariskiStage_mono l₀ hl₀)
    (fun n ↦ stalkSubringOver_le_of_lift _ _ (zariskiStage X V l₀ hl₀ n).lift_fromBase)
    (hfrac_zariskiStage l₀ hl₀)
    (fun n _ hx hunit ↦
      inv_mem_stalkSubringOver_of_isUnit _ _ (zariskiStage X V l₀ hl₀ n).lift_fromBase hx hunit)
    (fun n ↦ (zariskiStage X V l₀ hl₀ n).exists_div_mem_stalkSubringOver_next)
    (by rintro _ ⟨r, rfl⟩; exact hB_le_fun r)
    ⟨s, hsV, hsB.trans (Subring.closure_mono (Set.union_subset_union_left _ hle0))⟩
    (exists_div_mem_range_of_isAffineOpen f hW hηW (by rintro _ ⟨r, rfl⟩; exact hB_le_fun r))

private theorem ord_eq_of_stalkSubringOver_eq [IsLocallyNoetherian Y] (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] (p : Z ⟶ X) [IsDominant p] [IsIso p.functionFieldMap] {z : Z}
    (e : Z.presheaf.stalk z ≃+* divisorialValuationSubring f η)
    (he : ∀ a, (e a : X.functionField) = stalkToBaseFunctionField p z a)
    (hcoZ : Order.coheight z = 1) (hcoY : Order.coheight η = 1) (g : X.functionField) :
    Z.ord (p.functionFieldMap g) z = Y.ord (f.functionFieldMap g) η := by
  let σ : Z.presheaf.stalk z ≃+* Y.presheaf.stalk η :=
    e.trans (stalkEquivDivisorialValuationSubring f η).symm
  let τ : Z.functionField →+* Y.functionField := (inv p.functionFieldMap ≫ f.functionFieldMap).hom
  have hτ_apply (x) : τ x = f.functionFieldMap.hom ((inv p.functionFieldMap).hom x) := by
    dsimp only [τ]; rw [CommRingCat.hom_comp, RingHom.comp_apply]
  have hcompat (a : Z.presheaf.stalk z) : τ (algebraMap (Z.presheaf.stalk z) Z.functionField a) =
      algebraMap (Y.presheaf.stalk η) Y.functionField (σ a) := by
    have hs : (e a : X.functionField) = (inv f.functionFieldMap).hom
        (algebraMap (Y.presheaf.stalk η) Y.functionField (σ a)) := by
      simpa [σ] using coe_stalkEquivDivisorialValuationSubring f η (σ a)
    rw [hτ_apply, ← stalkToBaseFunctionField_apply, ← he a, hs, ← RingHom.comp_apply,
      ← CommRingCat.hom_comp, IsIso.inv_hom_id, CommRingCat.hom_id, RingHom.id_apply]
  have hτ : τ (p.functionFieldMap.hom g) = f.functionFieldMap.hom g := by
    rw [hτ_apply, ← RingHom.comp_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
      ← CommRingCat.hom_comp, IsIso.hom_inv_id_assoc]
  have : Ring.KrullDimLE 1 (Z.presheaf.stalk z) := krullDimLE_of_coheight_le hcoZ.le
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk η) := krullDimLE_of_coheight_le hcoY.le
  have hordFrac := TauCeti.Ring.ordFrac_map_of_ringEquiv σ τ hcompat (p.functionFieldMap.hom g)
  rw [hτ] at hordFrac
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hcoZ, Scheme.ord_eq_ordHom_of_coheight_eq_one hcoY]
  exact congrArg (fun x ↦ Multiplicative.toAdd (WithZero.unzeroD 1 x)) hordFrac.symm

private lemma coheight_eq_one_of_isDiscreteValuationRing {S : Scheme.{u}} [IsIntegral S]
    (s : S) [IsDiscreteValuationRing (S.presheaf.stalk s)] : Order.coheight s = 1 := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_one, ← ringKrullDim_stalk_eq_coheight]
  exact IsDiscreteValuationRing.ringKrullDim_eq_one _

/-- **Zariski's lemma (Kollár–Mori, Lemma 2.45).** For a dominant locally of finite type birational
`f : Y ⟶ X` of locally Noetherian integral schemes and a DVR stalk `η : Y`, blowing up the center
reaches a stage with codimension-one center, DVR stalk `V`, and matching order of vanishing. -/
theorem zariskis_lemma [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [LocallyOfFiniteType f]
    (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    let V := divisorialValuationSubring f η
    let S := zariskiStage X V (divisorialCenterLift f η) (divisorialCenterLift_fromBase f η)
    ∃ n : ℕ, stalkSubringOver (S n).tower.toBase (S n).center = V.toSubring ∧
      IsDiscreteValuationRing ((S n).scheme.presheaf.stalk (S n).center) ∧
      Order.coheight (S n).center = 1 ∧ ∀ g : X.functionField,
        (S n).scheme.ord ((S n).tower.toBase.functionFieldMap g) (S n).center =
          Y.ord (f.functionFieldMap g) η := by
  intro V S
  obtain ⟨n, hn⟩ := exists_zariskiStage_stalkSubringOver_eq f η
  let Sn := S n
  let φ : Sn.scheme.presheaf.stalk Sn.center →+* V :=
    (stalkToBaseFunctionField Sn.tower.toBase Sn.center).codRestrict V.toSubring
      fun a ↦ hn ▸ ⟨a, rfl⟩
  have hbij : Function.Bijective φ := ⟨fun _ _ h ↦ stalkToBaseFunctionField_injective _ _
    (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦
      (hn.symm ▸ (hy : y ∈ V.toSubring) : y ∈ stalkSubringOver _ _).imp fun _ ha ↦ Subtype.ext ha⟩
  let eS : Sn.scheme.presheaf.stalk Sn.center ≃+* V := RingEquiv.ofBijective φ hbij
  have hDVR := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eS.symm
  have hcoS := coheight_eq_one_of_isDiscreteValuationRing Sn.center
  exact ⟨n, hn, hDVR, hcoS, ord_eq_of_stalkSubringOver_eq f η Sn.tower.toBase eS (fun _ ↦ rfl)
    hcoS (coheight_eq_one_of_isDiscreteValuationRing η)⟩

end ZariskisLemma

end TauCeti.AlgebraicGeometry
