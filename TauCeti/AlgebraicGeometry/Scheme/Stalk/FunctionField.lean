/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# Stalk subrings of the base function field

Along a dominant morphism inducing an isomorphism on generic stalks, a stalk on the source
embeds in the base function field. The resulting subrings compare under composition and under
lifts from the spectrum of a valuation ring.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace TauCeti.AlgebraicGeometry

universe u

/-- On an affine open, a germ is a fraction with denominator outside the point's prime. -/
theorem AlgebraicGeometry.IsAffineOpen.exists_mul_germ_eq_germ
    {X : AlgebraicGeometry.Scheme.{u}} {U : X.Opens} (hU : AlgebraicGeometry.IsAffineOpen U)
    {y : X} (hy : y ∈ U) (g : X.presheaf.stalk y) :
    ∃ x s : Γ(X, U), s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ∧
      IsUnit (X.presheaf.germ U y hy s) ∧
      g * X.presheaf.germ U y hy s = X.presheaf.germ U y hy x := by
  let _ := (X.presheaf.germ U y hy).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨x, ⟨s, hs⟩⟩, h⟩ := IsLocalization.surj (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl g
  refine ⟨x, s, hs, ?_, ?_⟩
  · simpa only [RingHom.algebraMap_toAlgebra (X.presheaf.germ U y hy).hom] using
      IsLocalization.map_units (X.presheaf.stalk y) ⟨s, hs⟩
  · simpa only [RingHom.algebraMap_toAlgebra (X.presheaf.germ U y hy).hom] using h

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [IrreducibleSpace X]

/-- The embedding of `𝒪_{Y,y}` into the generic stalk of the irreducible base `X`, along a
dominant morphism `p : Y ⟶ X` inducing an isomorphism on generic stalks. -/
noncomputable def stalkToBaseFunctionField [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) : Y.presheaf.stalk y →+* X.functionField :=
  (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) Y.functionField) ≫ inv p.functionFieldMap).hom

@[simp]
theorem stalkToBaseFunctionField_apply [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) (a : Y.presheaf.stalk y) :
    stalkToBaseFunctionField p y a =
      (inv p.functionFieldMap).hom (algebraMap (Y.presheaf.stalk y) Y.functionField a) := by
  rw [stalkToBaseFunctionField, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]

theorem stalkToBaseFunctionField_injective [IsIntegral Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) : Function.Injective (stalkToBaseFunctionField p y) :=
  (ConcreteCategory.bijective_of_isIso (inv p.functionFieldMap)).injective.comp
    (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField)

/-- The stalk `𝒪_{Y,y}` viewed as a subring of `X.functionField`. -/
noncomputable def stalkSubringOver [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) : Subring X.functionField :=
  (stalkToBaseFunctionField p y).range

/-- Membership in the stalk subring is witnessed by an element of the stalk. -/
theorem mem_stalkSubringOver_iff [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] {y : Y} {a : X.functionField} :
    a ∈ p.stalkSubringOver y ↔ ∃ b, p.stalkToBaseFunctionField y b = a := by
  rw [stalkSubringOver, RingHom.mem_range]

/-- The image of each stalk element lies in the stalk subring. -/
theorem stalkToBaseFunctionField_mem_stalkSubringOver [IrreducibleSpace Y] (p : Y ⟶ X)
    [IsDominant p] [IsIso p.functionFieldMap] (y : Y) (a : Y.presheaf.stalk y) :
    p.stalkToBaseFunctionField y a ∈ p.stalkSubringOver y :=
  p.mem_stalkSubringOver_iff.mpr ⟨a, rfl⟩

/-- Compatibility of `stalkSubringOver` with composition along `q : Z ⟶ Y` sending `z ↦ y`. -/
theorem stalkSubringOver_le_comp [IrreducibleSpace Y] [IrreducibleSpace Z] (p : Y ⟶ X)
    [IsDominant p] [IsIso p.functionFieldMap] (q : Z ⟶ Y) [IsDominant q] [IsIso q.functionFieldMap]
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

variable [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]
  {V : Subring X.functionField} [IsLocalRing V] (l : Spec (.of V) ⟶ Y)
  (hl : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l = fromBaseFunctionField p)

include hl in
/-- Along a valuative lift `l : Spec V ⟶ Y`, the stalk at the center maps into `V`. -/
theorem stalkSubringOver_le_of_lift :
    stalkSubringOver p (l (closedPoint (CommRingCat.of V))) ≤ V := by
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
/-- When `V ≠ ⊤`, the stalk at the center of `l : Spec V ⟶ Y` has positive Krull dimension. -/
theorem ringKrullDim_pos_of_lift (hV : V ≠ ⊤) :
    0 < ringKrullDim (Y.presheaf.stalk (l (closedPoint (CommRingCat.of V)))) := by
  by_contra h
  have hle := not_lt.mp h
  rw [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_zero, WithBot.coe_le_coe] at hle
  have hgen : l (closedPoint (CommRingCat.of V)) = genericPoint Y :=
    Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp (le_antisymm hle bot_le))
  have hsurj : stalkSubringOver p (l (closedPoint (CommRingCat.of V))) = ⊤ := by
    rw [hgen, eq_top_iff]
    refine fun x _ ↦ p.mem_stalkSubringOver_iff.mpr ⟨p.functionFieldMap.hom x, ?_⟩
    rw [stalkToBaseFunctionField_apply, RingHom.algebraMap_toAlgebra,
      TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply,
      ← RingHom.comp_apply, ← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id,
      RingHom.id_apply]
  exact hV (eq_top_iff.mpr fun x _ ↦ stalkSubringOver_le_of_lift p l hl (hsurj.symm ▸ trivial))

/-- Elements of an affine chart containing the valuative lift map into the stalk subring
at the image of the closed point. -/
theorem coe_ringHom_mem_stalkSubringOver_of_specMap_comp {Y' : Scheme.{u}} [IrreducibleSpace Y']
    (p' : Y' ⟶ X) [IsDominant p'] [IsIso p'.functionFieldMap]
    {V : Subring X.functionField} [IsLocalRing V] {B : Type u} [CommRing B]
    (c : Spec (.of B) ⟶ Y') [IsOpenImmersion c] (ψ : B →+* V)
    (hl' : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫
      (Spec.map (CommRingCat.ofHom ψ) ≫ c) = fromBaseFunctionField p') (z : B) :
    (ψ z : X.functionField) ∈ stalkSubringOver p'
      ((Spec.map (CommRingCat.ofHom ψ) ≫ c) (closedPoint (CommRingCat.of V))) := by
  let w : Spec (.of B) := Spec.map (CommRingCat.ofHom ψ) (closedPoint (CommRingCat.of V))
  have : IsIso (c.stalkMap w) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := c)).mp inferInstance).2 w
  let m : CommRingCat.of B ⟶ Y'.presheaf.stalk (c w) :=
    (Scheme.ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).presheaf.germ ⊤ w trivial ≫ inv (c.stalkMap w)
  have hm : m ≫ Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom ψ) ≫ c) =
      CommRingCat.ofHom ψ := by
    rw [Scheme.stalkClosedPointTo_comp]
    dsimp only [m]
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
      Scheme.germ_stalkClosedPointTo_Spec, Iso.inv_hom_id_assoc]
  have hcomp : m ≫ CommRingCat.ofHom (algebraMap (Y'.presheaf.stalk (c w)) Y'.functionField) ≫
      inv p'.functionFieldMap =
      CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap V X.functionField) :=
    (congrArg (m ≫ ·) (p'.stalkClosedPointTo_comp_of_specMap_eq (algebraMap V X.functionField)
      (Spec.map (CommRingCat.ofHom ψ) ≫ c) hl').symm).trans <|
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm)
  refine ⟨m z, (stalkToBaseFunctionField_apply _ _ _).trans ?_⟩
  have hval := congrArg (fun f : CommRingCat.of B ⟶ X.functionField ↦ f z) hcomp
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hval
  exact hval

end ValuativeLift

section FiniteType

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f] [IsIso f.functionFieldMap]

/-- Images of an affine chart over an affine open are generated over the base stalk
by finitely many elements of the chart image. -/
theorem exists_finset_closure_le_of_finiteType [LocallyOfFiniteType f] {η : Y}
    {U : X.Opens} (hU : IsAffineOpen U) (hηU : f η ∈ U) {W : Y.Opens} (hW : IsAffineOpen W)
    (hηW : η ∈ W) (hWU : W ≤ f ⁻¹ᵁ U) :
    have : Nonempty U := ⟨⟨f η, hηU⟩⟩
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    let ιW : Γ(Y, W) →+* X.functionField :=
      f.functionFieldEquiv.symm.toRingHom.comp (Y.germToFunctionField W).hom
    ∃ s' : Finset X.functionField, (s' : Set X.functionField) ⊆ Set.range ιW ∧
      ιW.range ≤ Subring.closure
        ((stalkSubringOver (𝟙 X) (f η) : Set X.functionField) ∪ (s' : Set X.functionField)) := by
  classical
  intro _ _ ιW
  let _ := (f.appLE U W hWU).hom.toAlgebra
  obtain ⟨s, hs⟩ := (f.finiteType_appLE hU hW hWU).out
  refine ⟨s.image ιW, fun x hx ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨g, _, rfl⟩ := hx; exact ⟨g, rfl⟩
  · have hgerm (r : Γ(X, U)) : ιW (algebraMap Γ(X, U) Γ(Y, W) r) ∈
        stalkSubringOver (𝟙 X) (f η) := by
      refine (mem_stalkSubringOver_iff (𝟙 X)).mpr ⟨X.presheaf.germ U (f η) hηU r, ?_⟩
      have hcomp : f.appLE U W hWU ≫ Y.germToFunctionField W ≫ inv f.functionFieldMap =
          X.germToFunctionField U := by
        rw [reassoc_of% (f.appLE_germToFunctionField U W hWU)]
        simp
      have h1 : ιW (algebraMap Γ(X, U) Γ(Y, W) r) = X.germToFunctionField U r := by
        simpa [ιW, RingHom.algebraMap_toAlgebra] using
          congrArg (fun h : Γ(X, U) ⟶ X.functionField ↦ h r) hcomp
      simp [h1, X.algebraMap_germ_eq_germToFunctionField hηU]
    rintro _ ⟨y, rfl⟩
    have hy' : y ∈ Subring.closure
        (Set.range (algebraMap Γ(X, U) Γ(Y, W)) ∪ (s : Set Γ(Y, W))) :=
      Algebra.mem_adjoin_iff.mp (hs ▸ Algebra.mem_top)
    refine Subring.closure_mono ?_ (Subring.mem_closure_image_of ιW hy')
    rintro _ ⟨y, ⟨r, rfl⟩ | hy, rfl⟩
    · exact Or.inl (hgerm r)
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ιW hy))

end FiniteType

end AlgebraicGeometry.Scheme.Hom
