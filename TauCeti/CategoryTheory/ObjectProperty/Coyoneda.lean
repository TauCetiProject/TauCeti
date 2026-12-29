/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Yoneda

/-!
# The preadditive coYoneda functor on a full subcategory

Let `P` be a property of objects of a preadditive category `C`. For an object `X` of the full
subcategory of `P`, the additive functor `Hom(X, -)` on the full subcategory is the restriction of
the additive functor `Hom(X, -)` on `C`
(`CategoryTheory.ObjectProperty.ιCompPreadditiveCoyonedaObjIso`). This lets a condition on
`Hom(X, -)` in the full subcategory, such as commuting with its coproducts, be tested in `C`.

It is the covariant counterpart of `CategoryTheory.ObjectProperty.preadditiveYonedaIsoRestricted`.
-/

public section

universe v u

open Opposite

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Preadditive C] (P : ObjectProperty C)

/-- The preadditive coYoneda functor of an object `X` of the full subcategory of `P` is that of
`X.obj`, restricted along the inclusion. It is `preadditiveYonedaIsoRestricted` with the two
variables exchanged. -/
def ιCompPreadditiveCoyonedaObjIso (X : P.FullSubcategory) :
    P.ι ⋙ preadditiveCoyoneda.obj (op X.obj) ≅ preadditiveCoyoneda.obj (op X) :=
  ((flipFunctor _ _ _).mapIso P.preadditiveYonedaIsoRestricted.symm).app (op X)

/-- The inverse comparison takes the underlying ambient morphism. -/
@[simp]
theorem ιCompPreadditiveCoyonedaObjIso_inv_app_apply {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (@AddCommGrpCat.Hom.hom
      ((preadditiveCoyoneda.obj (op X)).obj Y) ((preadditiveCoyoneda.obj (op X.obj)).obj Y.obj)
      ((P.ιCompPreadditiveCoyonedaObjIso X).inv.app Y)) f = f.hom :=
  P.preadditiveYonedaIsoRestricted_hom_app_app_apply Y (op X) f

/-- The comparison sends an ambient morphism to the corresponding full-subcategory morphism. -/
@[simp]
theorem ιCompPreadditiveCoyonedaObjIso_hom_app_apply {X Y : P.FullSubcategory}
    (f : X.obj ⟶ Y.obj) :
    (@AddCommGrpCat.Hom.hom
      ((preadditiveCoyoneda.obj (op X.obj)).obj Y.obj) ((preadditiveCoyoneda.obj (op X)).obj Y)
      ((P.ιCompPreadditiveCoyonedaObjIso X).hom.app Y)) f = homMk f := by
  have h := P.ιCompPreadditiveCoyonedaObjIso_inv_app_apply (homMk f : X ⟶ Y)
  exact (congrArg _ h.symm).trans
    (((P.ιCompPreadditiveCoyonedaObjIso X).app Y).addCommGroupIsoToAddEquiv.apply_symm_apply _)

end CategoryTheory.ObjectProperty
