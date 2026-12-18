/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Composition
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Oplax
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cat

/-!
# The span construction as a strict 2-functor

`TauCeti.SpanDbl.oplax2Functor` sends a category with pullbacks to its pseudo double
category of spans, a functor to its normal oplax span double functor, and a natural
transformation to the tight transformation given by its components at span apexes.
It preserves identities and composition strictly, including whiskering of 2-cells.

The construction assembles `mapFunctor` using `mapOplax_id` and `mapOplax_comp`.
The whiskering identities identify its action on horizontal compositions, so that
2-categorical constructions can be transported to double categories of spans.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738,
  [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
  {E : Type u₃} [Category.{v₃} E] [HasPullbacks E]

/-- The action on span transformations preserves left whiskering. -/
@[simp]
theorem mapNatTrans_whiskerLeft (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H) :
    mapNatTrans (Functor.whiskerLeft F α) =
      eqToHom (mapOplax_comp F G) ≫
        OplaxTightTrans.whiskerLeft (mapOplax F) (mapNatTrans α) ≫
          eqToHom (mapOplax_comp F H).symm := by
  have happ (a : SpanDbl C) :
      (PrelaxTightTrans.whiskerLeft (mapPrelax F)
        (mapNatTrans α).toPrelaxTightTrans).app a =
      (mapNatTrans (Functor.whiskerLeft F α)).app a := by
    apply InducedCategory.hom_ext
    simp +instances only [PrelaxTightTrans.whiskerLeft, Functor.whiskerLeft_app,
      mapNatTrans_app_hom]
    -- Compute the object projection of the mapped functor.
    rfl
  apply OplaxTightTrans.ext_toPrelax
  simp +instances only [OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerLeft_toPrelaxTightTrans]
  symm
  refine PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _
    (fun a ↦ heq_of_eq (happ a)) (fun {a b} m ↦ ?_)
  apply (Cell.cast_eq_iff_heq _ _ (happ a) (happ b)).mp
  apply cell_ext
  -- The composite functors determine definitionally equal span endpoint types.
  erw [cell_cast_hom, PrelaxTightTrans.whiskerLeft_appLoose, mapNatTrans_appLoose_hom,
    mapNatTrans_appLoose_hom]
  -- Compute the apex of the mapped span and the component of the whiskered transformation.
  rfl

/-- The action on span transformations preserves right whiskering. -/
@[simp]
theorem mapNatTrans_whiskerRight {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E) :
    mapNatTrans (Functor.whiskerRight α H) =
      eqToHom (mapOplax_comp F H) ≫
        OplaxTightTrans.whiskerRight (mapNatTrans α) (mapOplax H) ≫
          eqToHom (mapOplax_comp G H).symm := by
  have happ (a : SpanDbl C) :
      (PrelaxTightTrans.whiskerRight (mapNatTrans α).toPrelaxTightTrans
        (mapPrelax H)).app a =
      (mapNatTrans (Functor.whiskerRight α H)).app a := by
    apply InducedCategory.hom_ext
    simp +instances only [PrelaxTightTrans.whiskerRight, Functor.whiskerRight_app,
      mapPrelax_map_hom, mapNatTrans_app_hom]
    rfl
  apply OplaxTightTrans.ext_toPrelax
  simp +instances only [OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerRight_toPrelaxTightTrans]
  symm
  refine PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _
    (fun a ↦ heq_of_eq (happ a)) (fun {a b} m ↦ ?_)
  apply (Cell.cast_eq_iff_heq _ _ (happ a) (happ b)).mp
  apply cell_ext
  -- The composite functors determine definitionally equal span endpoint types.
  erw [cell_cast_hom, PrelaxTightTrans.whiskerRight_appLoose]
  -- Compute the underlying cell map before applying the apex component formulas.
  dsimp only [mapOplax, mapPrelax]
  rw [FramedHom.map_hom, mapNatTrans_appLoose_hom, mapNatTrans_appLoose_hom]
  rfl

/-- The strict 2-functor taking categories with pullbacks, arbitrary functors, and natural
transformations to span double categories, oplax double functors, and tight transformations. -/
-- Exposed so mapped endpoint categories compute in the characteristic lemmas below.
@[expose]
noncomputable def oplax2Functor :
    StrictPseudofunctor CatWithPullbacks.{u₁, v₁}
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
        rw [DblCatOplax.whiskerLeft_def]
        exact mapNatTrans_whiskerLeft F.hom.toFunctor α.hom.toNatTrans
      map₂_whisker_right α H := by
        rw [DblCatOplax.whiskerRight_def]
        exact mapNatTrans_whiskerRight α.hom.toNatTrans H.hom.toFunctor }

@[simp]
theorem oplax2Functor_obj (C : CatWithPullbacks.{u₁, v₁}) :
    oplax2Functor.obj C = DblCatOplax.of (SpanDbl C) := (rfl)

@[simp]
theorem oplax2Functor_map {C D : CatWithPullbacks.{u₁, v₁}} (F : C ⟶ D) :
    oplax2Functor.map F = mapOplax F.hom.toFunctor := (rfl)

@[simp]
theorem oplax2Functor_map₂ {C D : CatWithPullbacks.{u₁, v₁}} {F G : C ⟶ D} (α : F ⟶ G) :
    oplax2Functor.map₂ α = mapNatTrans α.hom.toNatTrans := (rfl)

end TauCeti.SpanDbl
