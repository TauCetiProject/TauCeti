/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Composition
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Oplax
public import TauCeti.CategoryTheory.Limits.PullbackCat

/-!
# The span construction as a strict 2-functor

The span double category construction defines a strict 2-functor from categories with
pullbacks, arbitrary functors, and natural transformations to pseudo double categories,
oplax double functors, and tight transformations. In particular the induced action on
natural transformations respects both whiskerings, with equality transports supplied by
the strict composition law.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
  {E : Type u₃} [Category.{v₃} E] [HasPullbacks E]

-- Compare a whiskered span transformation with the image of a natural transformation:
-- transport the endpoints once, then test tight components and apex maps.
private theorem mapNatTrans_eq_eqToHom_conj {F G : C ⥤ D} (α : F ⟶ G)
    {F' G' : OplaxDoubleFunctor (SpanDbl C) (SpanDbl D)}
    (hF : mapOplax F = F') (hG : mapOplax G = G') (τ : F' ⟶ G')
    (happ : ∀ a, HEq (τ.app a) ((mapNatTrans α).app a))
    (hloose : ∀ {a b} (m : PseudoDoubleCategoryStruct.Loose a b),
      HEq (FramedHom.hom (τ.appLoose m)) (α.app m.apex)) :
    mapNatTrans α = eqToHom hF ≫ τ ≫ eqToHom hG.symm := by
  subst hF hG
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  symm
  refine OplaxTightTrans.ext (fun a ↦ eq_of_heq (happ a)) ?_
  intro a b m
  apply cell_ext
  rw [cell_cast_hom, mapNatTrans_appLoose_hom]
  exact eq_of_heq (hloose m)

/-- The action on natural transformations respects left whiskering. -/
theorem mapNatTrans_whiskerLeft (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H) :
    mapNatTrans (Functor.whiskerLeft F α) =
      eqToHom (mapOplax_comp F G) ≫
        OplaxTightTrans.whiskerLeft (mapOplax F) (mapNatTrans α) ≫
          eqToHom (mapOplax_comp F H).symm := by
  refine mapNatTrans_eq_eqToHom_conj _ (mapOplax_comp F G) (mapOplax_comp F H) _ ?_ ?_
  · intro a
    simp only [OplaxTightTrans.whiskerLeft_toPrelaxTightTrans,
      PrelaxTightTrans.whiskerLeft_toNatTrans, mapNatTrans_toNatTrans]
    -- Left whiskering evaluates α at F.obj a.of; ofCat wraps this same component.
    rfl
  · intro a b m
    rw [OplaxTightTrans.whiskerLeft_toPrelaxTightTrans,
      PrelaxTightTrans.whiskerLeft_appLoose, mapNatTrans_appLoose_hom]
    -- Span.map has apex F.obj m.apex, where the left-whiskered α is evaluated.
    rfl

/-- The action on natural transformations respects right whiskering. -/
theorem mapNatTrans_whiskerRight {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E) :
    mapNatTrans (Functor.whiskerRight α H) =
      eqToHom (mapOplax_comp F H) ≫
        OplaxTightTrans.whiskerRight (mapNatTrans α) (mapOplax H) ≫
          eqToHom (mapOplax_comp G H).symm := by
  refine mapNatTrans_eq_eqToHom_conj _ (mapOplax_comp F H) (mapOplax_comp G H) _ ?_ ?_
  · intro a
    simp only [OplaxTightTrans.whiskerRight_toPrelaxTightTrans,
      PrelaxTightTrans.whiskerRight_toNatTrans, mapNatTrans_toNatTrans]
    -- mapPrelax H maps the wrapped component by H.map, as does right whiskering.
    rfl
  · intro a b m
    rw [OplaxTightTrans.whiskerRight_toPrelaxTightTrans,
      PrelaxTightTrans.whiskerRight_appLoose]
    exact ((mapPrelax_mapCell_hom H ((mapNatTrans α).appLoose m)).trans
      (congrArg H.map (mapNatTrans_appLoose_hom α m))).heq

/-- The strict 2-functor sending a category with pullbacks to its span double category.
Every functor induces a normal oplax double functor, without a preservation hypothesis. -/
-- Exposed so the endpoints of mapped functors and natural transformations compute.
@[expose]
noncomputable def strictPseudofunctor :
    StrictPseudofunctor
      (Bicategory.InducedBicategory Cat.{v₁, u₁} PullbackCat.toCat)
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
        rw [conj_eqToHom_iff_heq', DblCatOplax.whiskerLeft_def]
        exact (congrArg (fun η ↦ mapNatTrans η)
          (Cat.whiskerLeft_toNatTrans F.hom α.hom)).heq.trans
            ((conj_eqToHom_iff_heq' ..).mp
              (mapNatTrans_whiskerLeft F.hom.toFunctor α.hom.toNatTrans))
      map₂_whisker_right α H := by
        rw [conj_eqToHom_iff_heq', DblCatOplax.whiskerRight_def]
        exact (congrArg (fun η ↦ mapNatTrans η)
          (Cat.whiskerRight_toNatTrans H.hom α.hom)).heq.trans
            ((conj_eqToHom_iff_heq' ..).mp
              (mapNatTrans_whiskerRight α.hom.toNatTrans H.hom.toFunctor)) }

variable {A B : Bicategory.InducedBicategory Cat.{v₁, u₁} PullbackCat.toCat}

@[simp]
theorem strictPseudofunctor_obj (A : Bicategory.InducedBicategory Cat.{v₁, u₁} PullbackCat.toCat) :
    strictPseudofunctor.obj A = DblCatOplax.of (SpanDbl A) := (rfl)

@[simp]
theorem strictPseudofunctor_map (F : A ⟶ B) :
    strictPseudofunctor.map F = mapOplax F.hom.toFunctor := (rfl)

@[simp]
theorem strictPseudofunctor_map₂ {F G : A ⟶ B} (α : F ⟶ G) :
    strictPseudofunctor.map₂ α = mapNatTrans α.hom.toNatTrans := (rfl)

/-- The span 2-functor sends every functor to a normal oplax double functor. -/
instance (F : A ⟶ B) : (strictPseudofunctor.map F).IsNormal := by
  rw [strictPseudofunctor_map]
  exact isNormal_mapOplax F.hom.toFunctor

end TauCeti.SpanDbl
