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
  refine Pseudofunctor.hext rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext_inv
    rw [comp_mapId_inv, comp_mapId_inv, prod_map₂]
    simp only [prod_mapId_inv, Bicategory.Prod.sectL_map₂,
      Bicategory.Prod.sectL_mapId_inv, Pseudofunctor.id_mapId, Iso.refl_inv]
    -- Evaluate in the product hom-category: the moving component is `F`'s inverse
    -- identity comparison, while the fixed component is the identity at `c`.
    change
      ((F.mapId a).inv ≫ F.map₂ (𝟙 (𝟙 a)), 𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c)) =
        (𝟙 (𝟙 (F.obj a)) ≫ (F.mapId a).inv, 𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c))
    exact Prod.ext (by simp) rfl
  · intro a b d f g
    apply heq_of_eq
    apply Iso.ext_inv
    rw [comp_mapComp_inv, comp_mapComp_inv, prod_map₂]
    simp only [prod_mapComp_inv, Bicategory.Prod.sectL_map₂,
      Bicategory.Prod.sectL_mapComp_inv, Pseudofunctor.id_mapComp, Iso.refl_inv]
    -- Component evaluation now exposes `F`'s inverse composition comparison in
    -- the moving coordinate and the right unitor of the fixed identity arrow.
    change
      ((F.mapComp f g).inv ≫ F.map₂ (𝟙 (f ≫ g)),
          𝟙 (𝟙 c ≫ 𝟙 c) ≫ (ρ_ (𝟙 c)).hom) =
        (𝟙 (F.map f ≫ F.map g) ≫ (F.mapComp f g).inv,
          (ρ_ (𝟙 c)).hom ≫ 𝟙 (𝟙 c))
    exact Prod.ext (by simp) (by simp)

/-- A right product section commutes with applying a weak functor in its moving factor. -/
@[simp]
theorem sectR_comp_id_prod (F : A ⥤ᵖ B) (c : C) :
    (Bicategory.Prod.sectR c A).toPseudofunctor.comp ((id C).prod F) =
      F.comp (Bicategory.Prod.sectR c B).toPseudofunctor := by
  refine Pseudofunctor.hext rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext_inv
    rw [comp_mapId_inv, comp_mapId_inv, prod_map₂]
    simp only [prod_mapId_inv, Bicategory.Prod.sectR_map₂,
      Bicategory.Prod.sectR_mapId_inv, Pseudofunctor.id_mapId, Iso.refl_inv]
    -- Evaluate in the product hom-category: the fixed component is the identity
    -- at `c`, while the moving component is `F`'s inverse identity comparison.
    change
      (𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c), (F.mapId a).inv ≫ F.map₂ (𝟙 (𝟙 a))) =
        (𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c), 𝟙 (𝟙 (F.obj a)) ≫ (F.mapId a).inv)
    exact Prod.ext rfl (by simp)
  · intro a b d f g
    apply heq_of_eq
    apply Iso.ext_inv
    rw [comp_mapComp_inv, comp_mapComp_inv, prod_map₂]
    simp only [prod_mapComp_inv, Bicategory.Prod.sectR_map₂,
      Bicategory.Prod.sectR_mapComp_inv, Pseudofunctor.id_mapComp, Iso.refl_inv]
    -- Component evaluation exposes the right unitor of the fixed identity arrow
    -- first and `F`'s inverse composition comparison in the moving coordinate.
    change
      (𝟙 (𝟙 c ≫ 𝟙 c) ≫ (ρ_ (𝟙 c)).hom,
          (F.mapComp f g).inv ≫ F.map₂ (𝟙 (f ≫ g))) =
        ((ρ_ (𝟙 c)).hom ≫ 𝟙 (𝟙 c),
          𝟙 (F.map f ≫ F.map g) ≫ (F.mapComp f g).inv)
    exact Prod.ext (by simp) (by simp)

end Sections

end CategoryTheory.Pseudofunctor
