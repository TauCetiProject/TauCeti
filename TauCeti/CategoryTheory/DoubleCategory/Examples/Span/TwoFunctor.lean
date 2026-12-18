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
# The span 2-functor

The construction of spans is a strict 2-functor from categories with pullbacks,
arbitrary functors and natural transformations to pseudo double categories, oplax
double functors and tight transformations. It sends a natural transformation to the
tight transformation whose components are its components at objects and at span apexes.

`SpanDbl.twoFunctor` bundles this action. Its values on functors are normal oplax
double functors; they are pseudo precisely when the functor preserves pullbacks.
The whiskering identities establish compatibility with horizontal composition of
natural transformations, in addition to the existing vertical composition laws.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃ u v

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits
open PseudoDoubleCategoryStruct

section Whiskering

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
  {E : Type u₃} [Category.{v₃} E] [HasPullbacks E]

/-- Applying spans to a left-whiskered natural transformation agrees with left whiskering
the induced tight transformation, with boundaries identified by strict composition. -/
theorem mapNatTrans_whiskerLeft (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H) :
    mapNatTrans (Functor.whiskerLeft F α) =
      eqToHom (mapOplax_comp F G) ≫ OplaxTightTrans.whiskerLeft (mapOplax F) (mapNatTrans α) ≫
        eqToHom (mapOplax_comp F H).symm := by
  apply OplaxTightTrans.ext_toPrelax
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerLeft_toPrelaxTightTrans]
  -- The strict composition equalities reduce to reflexivity on the underlying prelax data.
  change (mapNatTrans (Functor.whiskerLeft F α)).toPrelaxTightTrans =
    𝟙 _ ≫ PrelaxTightTrans.whiskerLeft (mapPrelax F) (mapNatTrans α).toPrelaxTightTrans ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  refine PrelaxTightTrans.ext (fun a ↦ ?_) (fun {a b} m ↦ ?_)
  · apply InducedCategory.hom_ext
    simp only [PrelaxTightTrans.whiskerLeft_toNatTrans, Functor.whiskerLeft_app,
      mapNatTrans_app_hom]
    -- The mapped object is the wrapper of F.obj a.of.
    rfl
  · apply cell_ext
    rw [cell_cast_hom, PrelaxTightTrans.whiskerLeft_appLoose]
    simp only [mapNatTrans_appLoose_hom, Functor.whiskerLeft_app]
    -- Mapping a span sends its apex to F.obj m.apex.
    rfl

/-- Applying spans to a right-whiskered natural transformation agrees with right whiskering
the induced tight transformation, with boundaries identified by strict composition. -/
theorem mapNatTrans_whiskerRight {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E) :
    mapNatTrans (Functor.whiskerRight α H) =
      eqToHom (mapOplax_comp F H) ≫ OplaxTightTrans.whiskerRight (mapNatTrans α) (mapOplax H) ≫
        eqToHom (mapOplax_comp G H).symm := by
  apply OplaxTightTrans.ext_toPrelax
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerRight_toPrelaxTightTrans]
  -- The strict composition equalities reduce to reflexivity on the underlying prelax data.
  change (mapNatTrans (Functor.whiskerRight α H)).toPrelaxTightTrans =
    𝟙 _ ≫ PrelaxTightTrans.whiskerRight (mapNatTrans α).toPrelaxTightTrans (mapPrelax H) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  refine PrelaxTightTrans.ext (fun a ↦ ?_) (fun {a b} m ↦ ?_)
  · apply InducedCategory.hom_ext
    simp only [PrelaxTightTrans.whiskerRight_toNatTrans, Functor.whiskerRight_app,
      mapNatTrans_app_hom, mapPrelax_map_hom]
  · apply cell_ext
    rw [cell_cast_hom, PrelaxTightTrans.whiskerRight_appLoose]
    simp only [mapNatTrans_appLoose_hom, Functor.whiskerRight_app, mapPrelax_mapCell_hom]

end Whiskering

/-- The strict 2-functor taking a category with pullbacks to its span double category.
No pullback preservation is required of the functors in the source. -/
-- Exposed so its object and arrow maps compute in the types of mapped 2-cells.
@[expose]
noncomputable def twoFunctor : StrictPseudofunctor PullbackCat.{u, v}
    DblCatOplax.{u, v, max u v, v} :=
  StrictPseudofunctor.mk''
    { obj C := DblCatOplax.of (SpanDbl C)
      map F := mapOplax F.hom.toFunctor
      map₂ α := mapNatTrans α.hom.toNatTrans
      map₂_id F := mapNatTrans_id F.hom.toFunctor
      map₂_comp α β := mapNatTrans_comp α.hom.toNatTrans β.hom.toNatTrans
      map_id C := mapOplax_id
      map_comp F G := mapOplax_comp F.hom.toFunctor G.hom.toFunctor
      map₂_whisker_left {_ _ _} F {_ _} α := by
        rw [DblCatOplax.whiskerLeft_def]
        exact mapNatTrans_whiskerLeft F.hom.toFunctor α.hom.toNatTrans
      map₂_whisker_right α H := by
        rw [DblCatOplax.whiskerRight_def]
        exact mapNatTrans_whiskerRight α.hom.toNatTrans H.hom.toFunctor }

@[simp]
theorem twoFunctor_obj (C : PullbackCat.{u, v}) :
    twoFunctor.obj C = DblCatOplax.of (SpanDbl C) := (rfl)

@[simp]
theorem twoFunctor_map {C D : PullbackCat.{u, v}} (F : C ⟶ D) :
    twoFunctor.map F = mapOplax F.hom.toFunctor := (rfl)

@[simp]
theorem twoFunctor_map₂ {C D : PullbackCat.{u, v}} {F G : C ⟶ D} (α : F ⟶ G) :
    twoFunctor.map₂ α = mapNatTrans α.hom.toNatTrans := (rfl)

/-- The span 2-functor takes every functor to a normal oplax double functor. -/
instance isNormal_twoFunctor_map {C D : PullbackCat.{u, v}} (F : C ⟶ D) :
    (twoFunctor.map F).IsNormal :=
  isNormal_mapOplax F.hom.toFunctor

end TauCeti.SpanDbl
