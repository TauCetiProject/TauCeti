/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Full subcategories of categories of structured arrows

Let `T : A ⥤ B` be a functor and `Z` an object of `B`. Functors to a full subcategory of
`StructuredArrow Z T`, and morphisms in it, are often given by data in `A` together with morphisms
out of `Z`. We show that equal morphisms out of `Z` give equal functors and equal arrows. The
equalities of objects which this involves need no transport.

## Main results

* `CategoryTheory.ObjectProperty.lift_toStructuredArrow_congr`: the case of functors.
* `CategoryTheory.ObjectProperty.arrow_mk_homMk_structuredArrow`: the case of arrows.
-/

public section

namespace CategoryTheory.ObjectProperty

/-- Two functors to a full subcategory of a category of structured arrows agree if they are given by
the same functor and the same morphisms. -/
theorem lift_toStructuredArrow_congr {K A B : Type*} [Category* K] [Category* A]
    [Category* B] {Z : B} {T : A ⥤ B} {G : K ⥤ A} {P : ObjectProperty (StructuredArrow Z T)}
    {f f' : ∀ X, Z ⟶ T.obj (G.obj X)} (hff' : ∀ X, f X = f' X)
    (h : ∀ {X Y : K} (g : X ⟶ Y), f X ≫ T.map (G.map g) = f Y)
    (h' : ∀ {X Y : K} (g : X ⟶ Y), f' X ≫ T.map (G.map g) = f' Y)
    (p : ∀ X, P ((G.toStructuredArrow Z T f h).obj X))
    (p' : ∀ X, P ((G.toStructuredArrow Z T f' h').obj X)) :
    P.lift (G.toStructuredArrow Z T f h) p = P.lift (G.toStructuredArrow Z T f' h') p' := by
  obtain rfl := funext hff'
  rfl

/-- An arrow of a full subcategory of a category of structured arrows is given by its underlying
morphism and the structure morphism of its source. -/
theorem arrow_mk_homMk_structuredArrow {A B : Type*} [Category* A] [Category* B] {Z : B} {T : A ⥤ B}
    {P : ObjectProperty (StructuredArrow Z T)} {X Y : P.FullSubcategory} (f : X ⟶ Y)
    {a : Z ⟶ T.obj X.obj.right} {b : Z ⟶ T.obj Y.obj.right} (ha : a = X.obj.hom)
    (w : a ≫ T.map f.hom.right = b) (pa : P (.mk a)) (pb : P (.mk b)) :
    Arrow.mk (P.homMk (X := ⟨_, pa⟩) (Y := ⟨_, pb⟩) (StructuredArrow.homMk f.hom.right w)) =
      Arrow.mk f := by
  subst ha
  obtain rfl : Y.obj.hom = b := (StructuredArrow.w f.hom).symm.trans w
  rfl

end CategoryTheory.ObjectProperty
