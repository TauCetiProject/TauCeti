/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Unit and counit of an equivalence restricted to full subcategories

Mathlib's `CategoryTheory.Equivalence.congrFullSubcategory` restricts an equivalence `e : C ≌ D` to
the full subcategories of corresponding properties. Its unit and counit are defined as preimages
under the fully faithful inclusions. On underlying morphisms they are those of `e`:
`CategoryTheory.Equivalence.congrFullSubcategory_unitIso_hom_app_hom` and
`CategoryTheory.Equivalence.congrFullSubcategory_counitIso_hom_app_hom`, and the same holds for
the inverses.
-/

public section

namespace CategoryTheory.Equivalence

variable {C D : Type*} [Category* C] [Category* D] {P : ObjectProperty C} {Q : ObjectProperty D}
  [Q.IsClosedUnderIsomorphisms] (e : C ≌ D) (h : Q.inverseImage e.functor = P)

/-- The unit of the equivalence of full subcategories induced by `e` has the unit of `e` as
underlying morphism. -/
theorem congrFullSubcategory_unitIso_hom_app_hom (X : P.FullSubcategory) :
    ((e.congrFullSubcategory h).unitIso.hom.app X).hom = e.unitIso.hom.app X.obj :=
  congr_app ((P.fullyFaithfulι.whiskeringRight _).map_preimage
    (X := 𝟭 _) (Y := (e.congrFullSubcategory h).functor ⋙ (e.congrFullSubcategory h).inverse)
    (P.ι.isoWhiskerLeft e.unitIso).hom) X

/-- The inverse of the unit of the equivalence of full subcategories induced by `e` has the inverse
of the unit of `e` as underlying morphism. -/
theorem congrFullSubcategory_unitIso_inv_app_hom (X : P.FullSubcategory) :
    ((e.congrFullSubcategory h).unitIso.inv.app X).hom = e.unitIso.inv.app X.obj :=
  congr_app ((P.fullyFaithfulι.whiskeringRight _).map_preimage
    (X := (e.congrFullSubcategory h).functor ⋙ (e.congrFullSubcategory h).inverse) (Y := 𝟭 _)
    (P.ι.isoWhiskerLeft e.unitIso).inv) X

/-- The counit of the equivalence of full subcategories induced by `e` has the counit of `e` as
underlying morphism. -/
theorem congrFullSubcategory_counitIso_hom_app_hom (Y : Q.FullSubcategory) :
    ((e.congrFullSubcategory h).counitIso.hom.app Y).hom = e.counitIso.hom.app Y.obj :=
  congr_app ((Q.fullyFaithfulι.whiskeringRight _).map_preimage
    (X := (e.congrFullSubcategory h).inverse ⋙ (e.congrFullSubcategory h).functor) (Y := 𝟭 _)
    (Q.ι.isoWhiskerLeft e.counitIso).hom) Y

/-- The inverse of the counit of the equivalence of full subcategories induced by `e` has the
inverse of the counit of `e` as underlying morphism. -/
theorem congrFullSubcategory_counitIso_inv_app_hom (Y : Q.FullSubcategory) :
    ((e.congrFullSubcategory h).counitIso.inv.app Y).hom = e.counitIso.inv.app Y.obj :=
  congr_app ((Q.fullyFaithfulι.whiskeringRight _).map_preimage
    (X := 𝟭 _) (Y := (e.congrFullSubcategory h).inverse ⋙ (e.congrFullSubcategory h).functor)
    (Q.ι.isoWhiskerLeft e.counitIso).inv) Y

end CategoryTheory.Equivalence
