/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Cartesian products of pseudofunctors

The product of two pseudofunctors between arbitrary bicategories acts componentwise
on objects, arrows and 2-cells. Its identity and composition comparisons are the
products of the given comparisons. All coherence equations hold componentwise.

This supplies the product operation needed to iterate a binary tensor pseudofunctor,
without requiring strictness of either factor or either comparison.
Postcomposition with either projection and composition of products are equations
of whole pseudofunctors, including their identity and composition comparisons.
The construction exposes its object and local-functor data so that dependent
arrow and 2-cell types reduce to the componentwise types. Ordinary characteristic
equations rewrite arrows, 2-cells and entire comparison isomorphisms. Their hom
and inverse formulas also compute both components of the comparisons.

Fixed-object sections commute with applying a weak pseudofunctor in the moving
coordinate. The inverse left and right unitor formulas are those of
`Bicategory.Prod.sectL` and `Bicategory.Prod.sectR`, respectively, in
`Mathlib.CategoryTheory.Bicategory.Product`.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ w₃ w₄ w₅ w₆ v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]
  {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- The cartesian product of two pseudofunctors, with componentwise comparisons. -/
@[expose]
def prod (F : Pseudofunctor B C) (G : Pseudofunctor D E) :
    Pseudofunctor (B × D) (C × E) where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors
    (fun a => (F.obj a.1, G.obj a.2))
    (fun a b => (F.toPrelaxFunctor.mapFunctor a.1 b.1).prod
      (G.toPrelaxFunctor.mapFunctor a.2 b.2))
  mapId a := Iso.prod (F.mapId a.1) (G.mapId a.2)
  mapComp f g := Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2)
  map₂_whisker_left := by
    intro a b c f g g' η
    exact Prod.ext (F.map₂_whisker_left f.1 η.1) (G.map₂_whisker_left f.2 η.2)
  map₂_whisker_right η g := Prod.ext
    (F.map₂_whisker_right η.1 g.1) (G.map₂_whisker_right η.2 g.2)
  map₂_associator f g h := Prod.ext
    (F.map₂_associator f.1 g.1 h.1) (G.map₂_associator f.2 g.2 h.2)
  map₂_left_unitor f := Prod.ext (F.map₂_left_unitor f.1) (G.map₂_left_unitor f.2)
  map₂_right_unitor f := Prod.ext (F.map₂_right_unitor f.1) (G.map₂_right_unitor f.2)

/-- The product pseudofunctor acts componentwise on objects. -/
@[simp]
theorem prod_obj (F : Pseudofunctor B C) (G : Pseudofunctor D E) (a : B × D) :
    (F.prod G).obj a = (F.obj a.1, G.obj a.2) := (rfl)

/-- The product pseudofunctor acts componentwise on arrows. -/
@[simp]
theorem prod_map (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b : B × D}
    (f : a ⟶ b) : (F.prod G).map f = (F.map f.1, G.map f.2) := (rfl)

/-- The product pseudofunctor acts componentwise on 2-cells. -/
@[simp]
theorem prod_map₂ (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b : B × D}
    {f g : a ⟶ b} (η : f ⟶ g) :
    (F.prod G).map₂ η = (F.map₂ η.1, G.map₂ η.2) := (rfl)

/-- The identity comparison is the product of the two identity comparisons. -/
theorem prod_mapId (F : Pseudofunctor B C) (G : Pseudofunctor D E) (a : B × D) :
    (F.prod G).mapId a = Iso.prod (F.mapId a.1) (G.mapId a.2) := (rfl)

/-- The forward identity comparison acts componentwise. -/
@[simp]
theorem prod_mapId_hom (F : Pseudofunctor B C) (G : Pseudofunctor D E) (a : B × D) :
    ((F.prod G).mapId a).hom = ((F.mapId a.1).hom, (G.mapId a.2).hom) := (rfl)

/-- The inverse identity comparison acts componentwise. -/
@[simp]
theorem prod_mapId_inv (F : Pseudofunctor B C) (G : Pseudofunctor D E) (a : B × D) :
    ((F.prod G).mapId a).inv = ((F.mapId a.1).inv, (G.mapId a.2).inv) := (rfl)

/-- The composition comparison is the product of the two composition comparisons. -/
theorem prod_mapComp (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b c : B × D}
    (f : a ⟶ b) (g : b ⟶ c) :
    (F.prod G).mapComp f g = Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2) := (rfl)

/-- The forward composition comparison acts componentwise. -/
@[simp]
theorem prod_mapComp_hom (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b c : B × D}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((F.prod G).mapComp f g).hom =
      ((F.mapComp f.1 g.1).hom, (G.mapComp f.2 g.2).hom) := (rfl)

/-- The inverse composition comparison acts componentwise. -/
@[simp]
theorem prod_mapComp_inv (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b c : B × D}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((F.prod G).mapComp f g).inv =
      ((F.mapComp f.1 g.1).inv, (G.mapComp f.2 g.2).inv) := (rfl)

/-- Projecting a product to its first factor gives the first pseudofunctor
precomposed with the corresponding source projection, including all comparisons. -/
@[simp]
theorem prod_comp_fst (F : Pseudofunctor B C) (G : Pseudofunctor D E) :
    (F.prod G).comp (Bicategory.Prod.fst C E).toPseudofunctor =
      (Bicategory.Prod.fst B D).toPseudofunctor.comp F := by
  -- The object and hom-functor data agree definitionally. Constructor congruence
  -- isolates the two comparison fields; coherence proofs agree by proof irrelevance.
  change Pseudofunctor.mk _ _ _ _ _ _ _ _ = Pseudofunctor.mk _ _ _ _ _ _ _ _
  congr 1
  · funext a
    apply Iso.ext
    -- At this hom-category, native composition and the strict projection's
    -- identity comparison reduce to these components; map₂_id then cancels them.
    change (F.mapId a.1).hom ≫ 𝟙 _ = F.map₂ (𝟙 (𝟙 a.1)) ≫ (F.mapId a.1).hom
    simp
  · funext a b c f g
    apply Iso.ext
    -- Native composition and projection comparisons have the displayed identity
    -- components after fixing both product arrows in the same hom-category.
    change (F.mapComp f.1 g.1).hom ≫ 𝟙 _ =
      F.map₂ (𝟙 (f.1 ≫ g.1)) ≫ (F.mapComp f.1 g.1).hom
    simp

/-- Projecting a product to its second factor gives the second pseudofunctor
precomposed with the corresponding source projection, including all comparisons. -/
@[simp]
theorem prod_comp_snd (F : Pseudofunctor B C) (G : Pseudofunctor D E) :
    (F.prod G).comp (Bicategory.Prod.snd C E).toPseudofunctor =
      (Bicategory.Prod.snd B D).toPseudofunctor.comp G := by
  -- The object and hom-functor data agree definitionally. Constructor congruence
  -- isolates the two comparison fields; coherence proofs agree by proof irrelevance.
  change Pseudofunctor.mk _ _ _ _ _ _ _ _ = Pseudofunctor.mk _ _ _ _ _ _ _ _
  congr 1
  · funext a
    apply Iso.ext
    -- At this hom-category, native composition and the strict projection's
    -- identity comparison reduce to these components; map₂_id then cancels them.
    change (G.mapId a.2).hom ≫ 𝟙 _ = G.map₂ (𝟙 (𝟙 a.2)) ≫ (G.mapId a.2).hom
    simp
  · funext a b c f g
    apply Iso.ext
    -- Native composition and projection comparisons have the displayed identity
    -- components after fixing both product arrows in the same hom-category.
    change (G.mapComp f.2 g.2).hom ≫ 𝟙 _ =
      G.map₂ (𝟙 (f.2 ≫ g.2)) ≫ (G.mapComp f.2 g.2).hom
    simp

/-- Composition of product pseudofunctors is the product of the composites,
including their identity and composition comparison isomorphisms. -/
@[simp]
theorem prod_comp_prod {J : Type u₅} [Bicategory.{w₅, v₅} J]
    {K : Type u₆} [Bicategory.{w₆, v₆} K]
    (F : Pseudofunctor B C) (G : Pseudofunctor D E)
    (H : Pseudofunctor C J) (I : Pseudofunctor E K) :
    (F.prod G).comp (H.prod I) = (F.comp H).prod (G.comp I) := (rfl)

section Sections

variable {A : Type u₅} [Bicategory.{w₅, v₅} A]

/-- A left product section commutes with applying a weak functor in its moving factor. -/
@[simp]
theorem sectL_comp_prod_id (F : A ⥤ᵖ B) (c : C) :
    (Bicategory.Prod.sectL A c).toPseudofunctor.comp (F.prod (id C)) =
      F.comp (Bicategory.Prod.sectL B c).toPseudofunctor := by
  dsimp only [Pseudofunctor.comp]
  refine Pseudofunctor.hext rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    have hL := Iso.trans_hom
      ((F.prod (id C)).map₂Iso ((Bicategory.Prod.sectL A c).mapId a))
      ((F.prod (id C)).mapId ((Bicategory.Prod.sectL A c).obj a))
    have hR := Iso.trans_hom
      ((Bicategory.Prod.sectL B c).map₂Iso (F.mapId a))
      ((Bicategory.Prod.sectL B c).mapId (F.obj a))
    erw [hL, hR]
    simp only [PrelaxFunctor.map₂Iso_hom]
    have hP := prod_map₂ F (id C) ((Bicategory.Prod.sectL A c).mapId a).hom
    erw [hP]
    -- Prove the fresh pair of cells without rewriting the dependent section object.
    have h :
        (F.map₂ (𝟙 (𝟙 a)) ≫ (F.mapId a).hom,
          (𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c))) =
        ((F.mapId a).hom ≫ 𝟙 (𝟙 (F.obj a)),
          (𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c))) := by
      simp only [PrelaxFunctor.map₂_id, Category.id_comp, Category.comp_id]
    simpa only [prod_mapId_hom, Bicategory.Prod.sectL_mapId_hom,
      Bicategory.Prod.sectL_map₂, Pseudofunctor.id_mapId, Iso.refl_hom] using! h
  · intro a b d f g
    apply heq_of_eq
    apply Iso.ext
    have hL := Iso.trans_hom
      ((F.prod (id C)).map₂Iso ((Bicategory.Prod.sectL A c).mapComp f g))
      ((F.prod (id C)).mapComp ((Bicategory.Prod.sectL A c).map f)
        ((Bicategory.Prod.sectL A c).map g))
    have hR := Iso.trans_hom
      ((Bicategory.Prod.sectL B c).map₂Iso (F.mapComp f g))
      ((Bicategory.Prod.sectL B c).mapComp (F.map f) (F.map g))
    erw [hL, hR]
    simp only [PrelaxFunctor.map₂Iso_hom]
    have hP := prod_map₂ F (id C) ((Bicategory.Prod.sectL A c).mapComp f g).hom
    erw [hP]
    -- The fixed inverse unitor is the original sectL_mapComp_hom component.
    have h :
        (F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom,
          ((ρ_ (𝟙 c)).inv ≫ 𝟙 (𝟙 c ≫ 𝟙 c))) =
        ((F.mapComp f g).hom ≫ 𝟙 (F.map f ≫ F.map g),
          (𝟙 (𝟙 c) ≫ (ρ_ (𝟙 c)).inv)) := by
      simp only [PrelaxFunctor.map₂_id, Category.id_comp, Category.comp_id]
    simpa only [prod_mapComp_hom, Bicategory.Prod.sectL_mapComp_hom,
      Bicategory.Prod.sectL_map₂, Pseudofunctor.id_mapComp, Iso.refl_hom] using! h

/-- A right product section commutes with applying a weak functor in its moving factor. -/
@[simp]
theorem sectR_comp_id_prod (F : A ⥤ᵖ B) (c : C) :
    (Bicategory.Prod.sectR c A).toPseudofunctor.comp ((id C).prod F) =
      F.comp (Bicategory.Prod.sectR c B).toPseudofunctor := by
  -- As above, reduce only the outer composition boundary before extensionality.
  dsimp only [Pseudofunctor.comp]
  refine Pseudofunctor.hext rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    -- Instantiate the hom projection at both actual comparison carriers.
    have hL := Iso.trans_hom (((id C).prod F).map₂Iso ((Bicategory.Prod.sectR c A).mapId a))
      (((id C).prod F).mapId ((Bicategory.Prod.sectR c A).obj a))
    have hR := Iso.trans_hom ((Bicategory.Prod.sectR c B).map₂Iso (F.mapId a))
      ((Bicategory.Prod.sectR c B).mapId (F.obj a))
    erw [hL, hR]
    simp only [PrelaxFunctor.map₂Iso_hom]
    -- Match the product 2-cell projection at the actual section comparison carrier.
    have hP := prod_map₂ (id C) F ((Bicategory.Prod.sectR c A).mapId a).hom
    erw [hP]
    -- Prove the two factor equations before transporting to the actual carrier.
    have h :
        ((𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c)),
          F.map₂ (𝟙 (𝟙 a)) ≫ (F.mapId a).hom) =
        ((𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c)),
          (F.mapId a).hom ≫ 𝟙 (𝟙 (F.obj a))) := by
      simp only [PrelaxFunctor.map₂_id, Category.id_comp, Category.comp_id]
    simpa only [prod_mapId_hom, Bicategory.Prod.sectR_mapId_hom,
      Bicategory.Prod.sectR_map₂, Pseudofunctor.id_mapId, Iso.refl_hom] using! h
  · intro a b d f g
    apply heq_of_eq
    apply Iso.ext
    -- Instantiate the hom projection at both actual comparison carriers.
    have hL := Iso.trans_hom (((id C).prod F).map₂Iso ((Bicategory.Prod.sectR c A).mapComp f g))
      (((id C).prod F).mapComp ((Bicategory.Prod.sectR c A).map f)
        ((Bicategory.Prod.sectR c A).map g))
    have hR := Iso.trans_hom ((Bicategory.Prod.sectR c B).map₂Iso (F.mapComp f g))
      ((Bicategory.Prod.sectR c B).mapComp (F.map f) (F.map g))
    erw [hL, hR]
    simp only [PrelaxFunctor.map₂Iso_hom]
    -- Match the product 2-cell projection at the actual section comparison carrier.
    have hP := prod_map₂ (id C) F ((Bicategory.Prod.sectR c A).mapComp f g).hom
    erw [hP]
    -- Preserve the fixed inverse right unitor in its original factor.
    have h :
        (((ρ_ (𝟙 c)).inv ≫ 𝟙 (𝟙 c ≫ 𝟙 c)),
          F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom) =
        ((𝟙 (𝟙 c) ≫ (ρ_ (𝟙 c)).inv),
          (F.mapComp f g).hom ≫ 𝟙 (F.map f ≫ F.map g)) := by
      simp only [PrelaxFunctor.map₂_id, Category.id_comp, Category.comp_id]
    simpa only [prod_mapComp_hom, Bicategory.Prod.sectR_mapComp_hom,
      Bicategory.Prod.sectR_map₂, Pseudofunctor.id_mapComp, Iso.refl_hom] using! h

end Sections

end CategoryTheory.Pseudofunctor
