/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.PullbackCat
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Composition
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Transformation
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Oplax

/-!
# The strict 2-functor of span double categories

The span construction is a strict 2-functor from categories with pullbacks, arbitrary
functors and natural transformations to pseudo double categories, oplax double functors and
tight transformations. The action on each hom-category is the existing `SpanDbl.mapFunctor`.
The whiskering laws identify its interaction with horizontal composition, completing the
functoriality of spans in the ambient category. Pullback preservation is unnecessary here:
it is exactly the condition for an induced oplax double functor to be pseudo.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits
open PseudoDoubleCategoryStruct

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
  {E : Type u₃} [Category.{v₃} E] [HasPullbacks E]

/-- The transformation induced by left whiskering is left whiskering of the induced
transformation, with the strict composition identifications at its endpoints. -/
@[simp]
theorem mapNatTrans_whiskerLeft (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H) :
    mapNatTrans (Functor.whiskerLeft F α) =
      eqToHom (mapOplax_comp F G) ≫ OplaxTightTrans.whiskerLeft (mapOplax F)
        (mapNatTrans α) ≫ eqToHom (mapOplax_comp F H).symm := by
  -- Full faithfulness reduces equality to the recovered ordinary natural transformations.
  apply fullyFaithfulMapFunctor.homEquiv.symm.injective
  dsimp only [Functor.FullyFaithful.homEquiv, Equiv.symm, Equiv.coe_fn_mk]
  erw [fullyFaithfulMapFunctor_preimage, fullyFaithfulMapFunctor_preimage]
  ext a
  simp only [natTransOfMapOplax_app, OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerLeft_toPrelaxTightTrans]
  -- Endpoint transports agree via mapOplax_comp; erw also unfolds their prelax endpoints.
  erw [(NatTrans.congr_app (PrelaxTightTrans.comp_toNatTrans
      (D := SpanDbl C) (E := SpanDbl E) _ _) ⟨a⟩).trans (NatTrans.comp_app _ _ _),
    (NatTrans.congr_app (PrelaxTightTrans.comp_toNatTrans
      (D := SpanDbl C) (E := SpanDbl E) _ _) ⟨a⟩).trans (NatTrans.comp_app _ _ _),
    PrelaxTightTrans.eqToHom_app, PrelaxTightTrans.eqToHom_app]
  erw [InducedCategory.comp_hom, InducedCategory.comp_hom,
    InducedCategory.eqToHom_hom, InducedCategory.eqToHom_hom]
  -- The tight object and arrow maps compute pointwise, independently of pullback choices.
  dsimp only [mapOplax, mapPrelax]
  simp only [Functor.comp_obj, Functor.comp_map, mapNatTrans_app_hom, Functor.whiskerLeft_app,
    PrelaxTightTrans.whiskerLeft_toNatTrans]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The transformation induced by right whiskering is right whiskering of the induced
transformation, with the strict composition identifications at its endpoints. -/
@[simp]
theorem mapNatTrans_whiskerRight {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E) :
    mapNatTrans (Functor.whiskerRight α H) =
      eqToHom (mapOplax_comp F H) ≫ OplaxTightTrans.whiskerRight (mapNatTrans α)
        (mapOplax H) ≫ eqToHom (mapOplax_comp G H).symm := by
  -- Full faithfulness reduces equality to the recovered ordinary natural transformations.
  apply fullyFaithfulMapFunctor.homEquiv.symm.injective
  dsimp only [Functor.FullyFaithful.homEquiv, Equiv.symm, Equiv.coe_fn_mk]
  erw [fullyFaithfulMapFunctor_preimage, fullyFaithfulMapFunctor_preimage]
  ext a
  simp only [natTransOfMapOplax_app, OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerRight_toPrelaxTightTrans]
  -- Endpoint transports agree via mapOplax_comp; erw also unfolds their prelax endpoints.
  erw [(NatTrans.congr_app (PrelaxTightTrans.comp_toNatTrans
      (D := SpanDbl C) (E := SpanDbl E) _ _) ⟨a⟩).trans (NatTrans.comp_app _ _ _),
    (NatTrans.congr_app (PrelaxTightTrans.comp_toNatTrans
      (D := SpanDbl C) (E := SpanDbl E) _ _) ⟨a⟩).trans (NatTrans.comp_app _ _ _),
    PrelaxTightTrans.eqToHom_app, PrelaxTightTrans.eqToHom_app]
  erw [InducedCategory.comp_hom, InducedCategory.comp_hom,
    InducedCategory.eqToHom_hom, InducedCategory.eqToHom_hom]
  -- The tight object and arrow maps compute pointwise, independently of pullback choices.
  dsimp only [mapOplax, mapPrelax]
  simp only [Functor.comp_obj, Functor.comp_map, mapNatTrans_app_hom, Functor.whiskerRight_app,
    PrelaxTightTrans.whiskerRight_toNatTrans, InducedCategory.homMk_hom]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The strict 2-functor sending a category with pullbacks to its span double category.
It sends every functor to its normal oplax span double functor and every natural
transformation to the tight transformation with its apex components. -/
-- Exposed so the mapped double categories compute in the types of the mapped functors.
@[expose]
noncomputable def toDblCatOplax : StrictPseudofunctor PullbackCat.{v₁, u₁}
    DblCatOplax.{u₁, v₁, max u₁ v₁, v₁} :=
  StrictPseudofunctor.mk''
    { obj C := DblCatOplax.of (SpanDbl C)
      map F := mapOplax F.hom.toFunctor
      map₂ α := mapNatTrans α.hom.toNatTrans
      map₂_id F := mapNatTrans_id F.hom.toFunctor
      map₂_comp α β := mapNatTrans_comp α.hom.toNatTrans β.hom.toNatTrans
      map_id C := mapOplax_id
      map_comp F G := mapOplax_comp F.hom.toFunctor G.hom.toFunctor
      map₂_whisker_left {_ _ _} F {_ _} α := by
        -- Unwrap the induced bicategory and Cat wrappers to state ordinary whiskering.
        change mapNatTrans (Functor.whiskerLeft F.hom.toFunctor α.hom.toNatTrans) = _
        rw [DblCatOplax.whiskerLeft_def]
        exact mapNatTrans_whiskerLeft F.hom.toFunctor α.hom.toNatTrans
      map₂_whisker_right α H := by
        -- Unwrap the induced bicategory and Cat wrappers to state ordinary whiskering.
        change mapNatTrans (Functor.whiskerRight α.hom.toNatTrans H.hom.toFunctor) = _
        rw [DblCatOplax.whiskerRight_def]
        exact mapNatTrans_whiskerRight α.hom.toNatTrans H.hom.toFunctor }

@[simp]
theorem toDblCatOplax_obj (C : PullbackCat.{v₁, u₁}) :
    toDblCatOplax.obj C = DblCatOplax.of (SpanDbl C) := (rfl)

@[simp]
theorem toDblCatOplax_map {C D : PullbackCat.{v₁, u₁}} (F : C ⟶ D) :
    toDblCatOplax.map F = mapOplax F.hom.toFunctor := (rfl)

@[simp]
theorem toDblCatOplax_map₂ {C D : PullbackCat.{v₁, u₁}} {F G : C ⟶ D} (α : F ⟶ G) :
    toDblCatOplax.map₂ α = mapNatTrans α.hom.toNatTrans := (rfl)

end TauCeti.SpanDbl
