/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.UnderlyingPresheaf
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lazard

/-!
# Flat modules as ind-objects

Over an essentially small additive category, a flat module is a filtered colimit of
representables. Forgetting the additive group structure identifies flat modules with
ind-objects. The colimit of additive representables along an ind-presentation gives
a flat lift of the underlying presheaf. The implication from an underlying ind-object
to flatness holds for any preadditive source.

See H. Krause, *Smashing subcategories and the telescope conjecture, an algebraic
approach*, Invent. Math. 139 (2000), §2.3, p. 115.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits

universe v u

namespace TauCeti.ModCat

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C]

private instance {A : Cᵒᵖ ⥤ Type v} (p : IndObjectPresentation A) :
    Flat (colimit (p.F ⋙ yoneda C)) := by
  have (j : p.I) : Flat ((p.F ⋙ yoneda C).obj j) := flat_yoneda_obj _
  exact Flat.of_isColimit (colimit.isColimit _)

private def indPresentationColimitIso {A : Cᵒᵖ ⥤ Type v} (p : IndObjectPresentation A) :
    (toPresheaf C).obj (colimit (p.F ⋙ yoneda C)) ≅ A :=
  IsColimit.coconePointsIsoOfNatIso (isColimitOfPreserves (toPresheaf C) (colimit.isColimit _))
    p.coconeIsColimit
    (Functor.associator _ _ _ ≪≫
      isoWhiskerLeft p.F (eqToIso (whiskering_preadditiveYoneda (C := C))))

private def indPresentationModuleIso {M : ModCat.{v} C}
    (p : IndObjectPresentation ((toPresheaf C).obj M)) : colimit (p.F ⋙ yoneda C) ≅ M := by
  let e := indPresentationColimitIso p
  let h := toPresheaf_map_surjective_colimit_yoneda p.F M e.hom
  let f := h.choose
  have : IsIso ((toPresheaf C).map f) := h.choose_spec.symm ▸ e.isIso_hom
  have := isIso_of_reflects_iso f (toPresheaf C)
  exact asIso f

/-- If a module's underlying presheaf is an ind-object, the module is flat. -/
theorem flat_of_isIndObject {M : ModCat.{v} C}
    (h : IsIndObject ((toPresheaf C).obj M)) : M.Flat := by
  obtain ⟨⟨p⟩⟩ := h
  exact Flat.of_iso (indPresentationModuleIso p)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A flat module on an essentially small additive category has an underlying ind-object. -/
theorem Flat.isIndObject [HasFiniteBiproducts C] [EssentiallySmall.{v} C]
    {M : ModCat.{v} C} [M.Flat] : IsIndObject ((toPresheaf C).obj M) := by
  obtain ⟨J, _, _, p, hp⟩ := Flat.ind_isFiniteFree (F := M)
  refine ObjectProperty.prop_of_isColimit IsIndObject (p.map (toPresheaf C)).isColimit fun j ↦ ?_
  obtain ⟨n, X, ⟨e⟩⟩ := isFiniteFree_iff_exists_iso_biproduct.mp (hp j)
  exact ObjectProperty.prop_of_iso (IsIndObject (C := C))
    ((toPresheaf C).mapIso ((yoneda C).mapBiproduct X ≪≫ e.symm)) (isIndObject_yoneda (⨁ X))

/-- Equational flatness agrees with the ind-object condition on the underlying presheaf. -/
theorem flat_iff_isIndObject [HasFiniteBiproducts C] [EssentiallySmall.{v} C]
    (M : ModCat.{v} C) : M.Flat ↔ IsIndObject ((toPresheaf C).obj M) :=
  ⟨fun _ ↦ Flat.isIndObject, flat_of_isIndObject⟩

variable (C) [HasFiniteBiproducts C] [EssentiallySmall.{v} C]

private def flatToIndPresheaf :
    (flat.{v} C).FullSubcategory ⥤ ObjectProperty.FullSubcategory (IsIndObject (C := C)) :=
  ObjectProperty.lift (IsIndObject (C := C)) ((flat C).ι ⋙ toPresheaf C) fun M ↦
    (flat_iff_isIndObject M.obj).mp M.property

private instance : (flatToIndPresheaf C).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ ((flat C).ι ⋙ toPresheaf C) _).Faithful

private instance : (flatToIndPresheaf C).Full where
  map_surjective {M N} f := by
    let p := ((flatToIndPresheaf C).obj M).property.presentation
    let e := indPresentationModuleIso p
    obtain ⟨g, hg⟩ := toPresheaf_map_surjective_colimit_yoneda p.F N.obj
      ((toPresheaf C).map e.hom ≫ f.hom)
    have h : (toPresheaf C).map (e.inv ≫ g) = f.hom := by
      rw [Functor.map_comp, hg]
      exact ((toPresheaf C).mapIso e).inv_hom_id_assoc _
    exact ⟨ObjectProperty.homMk (e.inv ≫ g), ObjectProperty.hom_ext _ h⟩

private instance : (flatToIndPresheaf C).EssSurj where
  mem_essImage A := by
    let p := A.property.presentation
    refine ⟨⟨colimit (p.F ⋙ yoneda C), inferInstanceAs (Flat _)⟩, ⟨?_⟩⟩
    exact ObjectProperty.isoMk _ (indPresentationColimitIso p)

/-- Forgetting the group structure gives an equivalence from flat modules to ind-objects. -/
def flatEquivInd : (flat.{v} C).FullSubcategory ≌ Ind C :=
  letI : (flatToIndPresheaf C).IsEquivalence := {}
  (flatToIndPresheaf C).asEquivalence.trans (Ind.equivalence C).symm

/-- The ind-object associated to a flat module has its underlying presheaf. -/
def flatEquivIndCompInclusion :
    (flatEquivInd C).functor ⋙ Ind.inclusion C ≅ (flat.{v} C).ι ⋙ toPresheaf C := by
  unfold flatEquivInd
  -- The functor of asEquivalence is the original functor. The inclusion of ind-objects
  -- is defined as the functor of Ind.equivalence followed by the full subcategory inclusion.
  exact Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (flatToIndPresheaf C)
      (Iso.inverseCompIso (G := Ind.equivalence C) (Iso.refl (Ind.inclusion C)))

/-- The equivalence sends the module represented by an object to its representable ind-object,
naturally in the representing object. -/
def flatEquivIndYonedaIso :
    (flat.{v} C).lift (yoneda C) flat_yoneda_obj ⋙ (flatEquivInd C).functor ≅ Ind.yoneda :=
  ((Ind.inclusion.fullyFaithful (C := C)).whiskeringRight C).preimageIso
    (Functor.associator _ _ _ ≪≫
      isoWhiskerLeft _ (flatEquivIndCompInclusion C) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight ((flat.{v} C).liftCompιIso _ _) (toPresheaf C) ≪≫
      eqToIso (whiskering_preadditiveYoneda (C := C)) ≪≫ Ind.yonedaCompInclusion.symm)

end

end TauCeti.ModCat
