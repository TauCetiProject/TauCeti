/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Cartesian products of pseudofunctors

The product of two pseudofunctors between arbitrary bicategories acts componentwise
on objects, arrows and 2-cells. Its identity and composition comparisons are the
products of the given comparisons. All coherence equations hold componentwise.

This supplies the product operation needed to iterate a binary tensor pseudofunctor,
without requiring strictness of either factor or either comparison.
Postcomposition with either projection and composition of products are equations
of whole pseudofunctors, including their identity and composition comparisons.
Dependent data can be transported along the public underlying-prelax-functor
equation. The resulting ordinary equalities rewrite arrows, 2-cells and complete
comparisons without exposing the constructor body. Heterogeneous formulas are
also provided for calculations which retain the original endpoints.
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

/-- The product's underlying data are the canonical componentwise local functors.
This equality transports all dependent arrow and comparison endpoints together. -/
theorem prod_toPrelaxFunctor (F : Pseudofunctor B C) (G : Pseudofunctor D E) :
    (F.prod G).toPrelaxFunctor = PrelaxFunctor.mkOfHomFunctors
      (fun a => (F.obj a.1, G.obj a.2))
      (fun a b => (F.toPrelaxFunctor.mapFunctor a.1 b.1).prod
        (G.toPrelaxFunctor.mapFunctor a.2 b.2)) := (rfl)

/-- After transporting its object endpoints, the arrow map is componentwise. -/
@[simp]
theorem prod_map_cast (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b : B × D}
    (f : a ⟶ b) :
    Eq.ndrec (motive := fun T : PrelaxFunctor (B × D) (C × E) => T.obj a ⟶ T.obj b)
      ((F.prod G).map f) (prod_toPrelaxFunctor F G) = (F.map f.1, G.map f.2) := by
  unfold prod
  rfl

/-- After transporting its object and arrow endpoints together, the 2-cell map
is componentwise. -/
@[simp]
theorem prod_map₂_cast (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b : B × D}
    {f g : a ⟶ b} (η : f ⟶ g) :
    Eq.ndrec (motive := fun T : PrelaxFunctor (B × D) (C × E) => T.map f ⟶ T.map g)
      ((F.prod G).map₂ η) (prod_toPrelaxFunctor F G) = (F.map₂ η.1, G.map₂ η.2) := by
  unfold prod
  rfl

/-- The entire identity comparison is componentwise after transporting the
underlying object and arrow data. -/
@[simp]
theorem prod_mapId_cast (F : Pseudofunctor B C) (G : Pseudofunctor D E) (a : B × D) :
    Eq.ndrec (motive := fun T : PrelaxFunctor (B × D) (C × E) =>
      T.map (𝟙 a) ≅ 𝟙 (T.obj a)) ((F.prod G).mapId a) (prod_toPrelaxFunctor F G) =
        Iso.prod (F.mapId a.1) (G.mapId a.2) := by
  unfold prod
  rfl

/-- The entire composition comparison is componentwise after transporting the
underlying object and arrow data. -/
@[simp]
theorem prod_mapComp_cast (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b c : B × D}
    (f : a ⟶ b) (g : b ⟶ c) :
    Eq.ndrec (motive := fun T : PrelaxFunctor (B × D) (C × E) =>
      T.map (f ≫ g) ≅ T.map f ≫ T.map g) ((F.prod G).mapComp f g)
        (prod_toPrelaxFunctor F G) = Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2) := by
  unfold prod
  rfl

/-- The product pseudofunctor acts componentwise on arrows. -/
theorem prod_map (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b : B × D}
    (f : a ⟶ b) : HEq ((F.prod G).map f) (F.map f.1, G.map f.2) := by
  unfold prod
  rfl

/-- The product pseudofunctor acts componentwise on 2-cells. -/
theorem prod_map₂ (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b : B × D}
    {f g : a ⟶ b} (η : f ⟶ g) : HEq ((F.prod G).map₂ η) (F.map₂ η.1, G.map₂ η.2) := by
  unfold prod
  rfl

/-- The identity comparison is the product of the two identity comparisons. -/
theorem prod_mapId (F : Pseudofunctor B C) (G : Pseudofunctor D E) (a : B × D) :
    HEq ((F.prod G).mapId a) (Iso.prod (F.mapId a.1) (G.mapId a.2)) := by
  unfold prod
  rfl

/-- The composition comparison is the product of the two composition comparisons. -/
theorem prod_mapComp (F : Pseudofunctor B C) (G : Pseudofunctor D E) {a b c : B × D}
    (f : a ⟶ b) (g : b ⟶ c) :
    HEq ((F.prod G).mapComp f g) (Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2)) := by
  unfold prod
  rfl

/-- Projecting a product to its first factor gives the first pseudofunctor
precomposed with the corresponding source projection, including all comparisons. -/
@[simp]
theorem prod_comp_fst (F : Pseudofunctor B C) (G : Pseudofunctor D E) :
    (F.prod G).comp (Bicategory.Prod.fst C E).toPseudofunctor =
      (Bicategory.Prod.fst B D).toPseudofunctor.comp F := by
  change Pseudofunctor.mk _ _ _ _ _ _ _ _ = Pseudofunctor.mk _ _ _ _ _ _ _ _
  congr 1
  · funext a
    apply Iso.ext
    change (F.mapId a.1).hom ≫ 𝟙 _ = F.map₂ (𝟙 (𝟙 a.1)) ≫ (F.mapId a.1).hom
    simp
  · funext a b c f g
    apply Iso.ext
    change (F.mapComp f.1 g.1).hom ≫ 𝟙 _ =
      F.map₂ (𝟙 (f.1 ≫ g.1)) ≫ (F.mapComp f.1 g.1).hom
    simp

/-- Projecting a product to its second factor gives the second pseudofunctor
precomposed with the corresponding source projection, including all comparisons. -/
@[simp]
theorem prod_comp_snd (F : Pseudofunctor B C) (G : Pseudofunctor D E) :
    (F.prod G).comp (Bicategory.Prod.snd C E).toPseudofunctor =
      (Bicategory.Prod.snd B D).toPseudofunctor.comp G := by
  change Pseudofunctor.mk _ _ _ _ _ _ _ _ = Pseudofunctor.mk _ _ _ _ _ _ _ _
  congr 1
  · funext a
    apply Iso.ext
    change (G.mapId a.2).hom ≫ 𝟙 _ = G.map₂ (𝟙 (𝟙 a.2)) ≫ (G.mapId a.2).hom
    simp
  · funext a b c f g
    apply Iso.ext
    change (G.mapComp f.2 g.2).hom ≫ 𝟙 _ =
      G.map₂ (𝟙 (f.2 ≫ g.2)) ≫ (G.mapComp f.2 g.2).hom
    simp

/-- Composition of product pseudofunctors is the product of the composites,
including their identity and composition comparison isomorphisms. -/
@[simp]
theorem comp_prod {J : Type u₅} [Bicategory.{w₅, v₅} J]
    {K : Type u₆} [Bicategory.{w₆, v₆} K]
    (F : Pseudofunctor B C) (G : Pseudofunctor D E)
    (H : Pseudofunctor C J) (I : Pseudofunctor E K) :
    (F.prod G).comp (H.prod I) = (F.comp H).prod (G.comp I) := (rfl)

end CategoryTheory.Pseudofunctor
