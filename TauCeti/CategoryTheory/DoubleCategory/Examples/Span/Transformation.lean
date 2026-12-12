/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Pseudo
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Tight transformations between pseudo span double functors

A natural transformation between pullback-preserving functors induces a tight transformation
between their pseudo span double functors. Its component at a span is the component of the
original natural transformation at the apex. This gives the hom-category action needed to
transport units and counits of ordinary adjunctions to span double categories.

`mapPseudoFunctor` packages this action on the full subcategory of pullback-preserving functors.
It is fully faithful: naturality against the identity-apex cell from a unit span to an arbitrary
span forces every loose component to be its tight component at the apex.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]

/-- A natural transformation between pullback-preserving functors induces a tight
transformation between the associated pseudo span double functors. -/
noncomputable def mapPseudoNatTrans {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) : mapPseudo F ⟶ mapPseudo G :=
  PseudoDoubleFunctor.tightTransOfOplax
    (eqToHom (mapPseudo_toOplax F) ≫ mapNatTrans α ≫ eqToHom (mapPseudo_toOplax G).symm)

@[simp]
theorem mapPseudoNatTrans_toPrelaxTightTrans {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) :
    (mapPseudoNatTrans α).toPrelaxTightTrans = (mapNatTrans α).toPrelaxTightTrans := by
  simp only [mapPseudoNatTrans, PseudoDoubleFunctor.tightTransOfOplax_toPrelaxTightTrans,
    OplaxTightTrans.comp_toPrelaxTightTrans, OplaxTightTrans.eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

@[simp]
theorem mapPseudoNatTrans_id (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] :
    mapPseudoNatTrans (𝟙 F) = 𝟙 (mapPseudo F) := by
  apply LaxTightTrans.ext_toPrelax
  simp only [mapPseudoNatTrans_toPrelaxTightTrans, mapNatTrans_id,
    OplaxTightTrans.id_toPrelaxTightTrans, PseudoDoubleFunctor.id_toPrelaxTightTrans]
  rfl

@[simp]
theorem mapPseudoNatTrans_comp {F G H : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    [PreservesLimitsOfShape WalkingCospan H] (α : F ⟶ G) (β : G ⟶ H) :
    mapPseudoNatTrans (α ≫ β) = mapPseudoNatTrans α ≫ mapPseudoNatTrans β := by
  apply LaxTightTrans.ext_toPrelax
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    mapPseudoNatTrans_toPrelaxTightTrans, mapNatTrans_comp,
    OplaxTightTrans.comp_toPrelaxTightTrans]
  rfl

/-- Recover a natural transformation from the tight components of a transformation between
pseudo span double functors. -/
def natTransOfMapPseudo {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (τ : mapPseudo F ⟶ mapPseudo G) : F ⟶ G where
  app a := (τ.app ⟨a⟩).hom
  naturality {a b} f := by
    exact congrArg InducedCategory.Hom.hom (τ.naturality
      (InducedCategory.homMk (X := (⟨a⟩ : SpanDbl C)) (Y := ⟨b⟩) f))

@[simp]
theorem natTransOfMapPseudo_app {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (τ : mapPseudo F ⟶ mapPseudo G) (a : C) :
    (natTransOfMapPseudo τ).app a = (τ.app ⟨a⟩).hom := (rfl)

/-- The apex component of a pseudo span transformation is determined by its tight component
at that apex. -/
@[simp]
theorem appLoose_hom_eq_app_apex {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (τ : mapPseudo F ⟶ mapPseudo G) {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom (τ.appLoose m) = (τ.app ⟨m.apex⟩).hom := by
  -- State the apex equations explicitly: the lax forgetful projection hides the pseudo
  -- comparisons from rewriting, but its underlying cells and their composites are unchanged.
  have hu : FramedHom.hom ((mapPseudo F).mapUnit (⟨m.apex⟩ : SpanDbl C)).hom ≫
        FramedHom.hom (τ.appLoose (looseId (⟨m.apex⟩ : SpanDbl C))) =
      (τ.app ⟨m.apex⟩).hom ≫
        FramedHom.hom ((mapPseudo G).mapUnit (⟨m.apex⟩ : SpanDbl C)).hom :=
    congrArg FramedHom.hom (τ.mapUnit_compat (⟨m.apex⟩ : SpanDbl C))
  rw [mapPseudo_mapUnit_hom_hom, mapPseudo_mapUnit_hom_hom] at hu
  have hu' : FramedHom.hom (τ.appLoose (looseId (⟨m.apex⟩ : SpanDbl C))) =
      (τ.app ⟨m.apex⟩).hom :=
    (Category.id_comp _).symm.trans (hu.trans (Category.comp_id _))
  let η : Cell (looseId (⟨m.apex⟩ : SpanDbl C)) m
      (InducedCategory.homMk m.l) (InducedCategory.homMk m.r) :=
    ⟨𝟙 m.apex, rfl, rfl⟩
  have h : F.map (FramedHom.hom η) ≫ FramedHom.hom (τ.appLoose m) =
      FramedHom.hom (τ.appLoose (looseId (⟨m.apex⟩ : SpanDbl C))) ≫
        G.map (FramedHom.hom η) := congrArg FramedHom.hom (τ.naturality_cell η)
  -- The apex map of η is an identity; applying either functor leaves it an identity.
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ FramedHom.hom (τ.appLoose m)) (F.map_id m.apex).symm).trans
      (h.trans ((congrArg₂ (· ≫ ·) hu' (G.map_id m.apex)).trans (Category.comp_id _))))

@[simp]
theorem natTransOfMapPseudo_mapPseudoNatTrans {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) : natTransOfMapPseudo (mapPseudoNatTrans α) = α := by
  ext a
  simp only [natTransOfMapPseudo_app, mapPseudoNatTrans_toPrelaxTightTrans,
    mapNatTrans_app_hom]

@[simp]
theorem mapPseudoNatTrans_natTransOfMapPseudo {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (τ : mapPseudo F ⟶ mapPseudo G) : mapPseudoNatTrans (natTransOfMapPseudo τ) = τ := by
  refine LaxTightTrans.ext (fun a ↦ ?_) (fun m ↦ ?_)
  · apply InducedCategory.hom_ext
    simp only [mapPseudoNatTrans_toPrelaxTightTrans, mapNatTrans_app_hom,
      natTransOfMapPseudo_app]
  · apply cell_ext
    simp only [cell_cast_hom, mapPseudoNatTrans_toPrelaxTightTrans,
      mapNatTrans_app_hom, natTransOfMapPseudo_app, appLoose_hom_eq_app_apex]
    rfl

/-- The hom-category action of spans on pullback-preserving functors and natural
transformations. -/
-- Exposed so its object map computes in the dependent morphism formula.
@[expose]
noncomputable def mapPseudoFunctor :
    ObjectProperty.FullSubcategory (fun F : C ⥤ D ↦ PreservesLimitsOfShape WalkingCospan F) ⥤
      PseudoDoubleFunctor (SpanDbl C) (SpanDbl D) where
  obj F := letI := F.property; mapPseudo F.obj
  map {F G} α := letI := F.property; letI := G.property; mapPseudoNatTrans α.hom
  map_id F := by
    let := F.property
    exact mapPseudoNatTrans_id F.obj
  map_comp {F G H} α β := by
    let := F.property
    let := G.property
    let := H.property
    exact mapPseudoNatTrans_comp α.hom β.hom

@[simp]
theorem mapPseudoFunctor_obj
    (F : ObjectProperty.FullSubcategory
      (fun F : C ⥤ D ↦ PreservesLimitsOfShape WalkingCospan F)) :
    mapPseudoFunctor.obj F = @mapPseudo C _ _ D _ _ F.obj F.property := (rfl)

@[simp]
theorem mapPseudoFunctor_map
    {F G : ObjectProperty.FullSubcategory
      (fun F : C ⥤ D ↦ PreservesLimitsOfShape WalkingCospan F)}
    (α : F ⟶ G) :
    mapPseudoFunctor.map α = @mapPseudoNatTrans C _ _ D _ _ F.obj G.obj F.property G.property
      α.hom := (rfl)

/-- Tight transformations between induced pseudo span double functors correspond exactly to
natural transformations between the original pullback-preserving functors. -/
def fullyFaithfulMapPseudoFunctor : (mapPseudoFunctor (C := C) (D := D)).FullyFaithful where
  preimage {F G} τ :=
    letI := F.property
    letI := G.property
    ObjectProperty.homMk (natTransOfMapPseudo τ)
  map_preimage {F G} τ := by
    let := F.property
    let := G.property
    exact mapPseudoNatTrans_natTransOfMapPseudo τ
  preimage_map {F G} α := by
    let := F.property
    let := G.property
    exact ObjectProperty.hom_ext _ (natTransOfMapPseudo_mapPseudoNatTrans α.hom)

@[simp]
theorem fullyFaithfulMapPseudoFunctor_preimage_hom
    {F G : ObjectProperty.FullSubcategory
      (fun F : C ⥤ D ↦ PreservesLimitsOfShape WalkingCospan F)}
    (τ : mapPseudoFunctor.obj F ⟶ mapPseudoFunctor.obj G) :
    (fullyFaithfulMapPseudoFunctor.preimage τ).hom =
      @natTransOfMapPseudo C _ _ D _ _ F.obj G.obj F.property G.property τ := (rfl)

instance : (mapPseudoFunctor (C := C) (D := D)).Full :=
  fullyFaithfulMapPseudoFunctor.full

instance : (mapPseudoFunctor (C := C) (D := D)).Faithful :=
  fullyFaithfulMapPseudoFunctor.faithful

end TauCeti.SpanDbl
