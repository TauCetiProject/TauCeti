/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Isomorphisms into full subcategories of functor categories, from evaluations

Let `P` be a property of functors `K ⥤ A`. Two functors `G H : X ⥤ P.FullSubcategory` are
isomorphic as soon as their evaluations at the objects of `K` are, naturally in the object of
`K` (`CategoryTheory.ObjectProperty.isoOfEvaluation`). The construction transposes the family of
isomorphisms with `CategoryTheory.flipFunctor` and lifts the result through the fully faithful
inclusion of the full subcategory. Categories of modules over a preadditive category, the
additive functors `Cᵒᵖ ⥤ AddCommGrpCat`, are the main example.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {K A X : Type*} [Category* K] [Category* A] [Category* X] {P : ObjectProperty (K ⥤ A)}
  {G H : X ⥤ P.FullSubcategory}
  (e : ∀ k : K, G ⋙ P.ι ⋙ (evaluation K A).obj k ≅ H ⋙ P.ι ⋙ (evaluation K A).obj k)
  (he : ∀ {k k' : K} (f : k ⟶ k'),
    Functor.whiskerLeft G (Functor.whiskerLeft P.ι ((evaluation K A).map f)) ≫ (e k').hom =
      (e k).hom ≫ Functor.whiskerLeft H (Functor.whiskerLeft P.ι ((evaluation K A).map f)))

/-- An isomorphism of functors into a full subcategory of a functor category, assembled from
isomorphisms between their evaluations at the objects of `K` which are natural in the object. -/
def isoOfEvaluation : G ≅ H :=
  (P.fullyFaithfulι.whiskeringRight X).preimageIso
    ((flipFunctor _ _ _).mapIso
      (NatIso.ofComponents (F := (G ⋙ P.ι).flip) (G := (H ⋙ P.ι).flip) e he))

@[simp]
theorem isoOfEvaluation_hom_app_hom_app (x : X) (k : K) :
    ((isoOfEvaluation e he).hom.app x).hom.app k = (e k).hom.app x :=
  (rfl)

@[simp]
theorem isoOfEvaluation_inv_app_hom_app (x : X) (k : K) :
    ((isoOfEvaluation e he).inv.app x).hom.app k = (e k).inv.app x :=
  (rfl)

end CategoryTheory.ObjectProperty
