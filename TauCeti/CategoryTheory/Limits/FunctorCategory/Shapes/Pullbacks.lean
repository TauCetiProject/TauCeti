/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Elements of a pullback of functors to types

Limits of functors `C ⥤ Type w` are computed pointwise, so an element at `c` of the pullback of
`f : X ⟶ Z` and `g : Y ⟶ Z` is a pair of an element of `X.obj c` and an element of `Y.obj c` with
the same image in `Z.obj c`. This file states it for Mathlib's chosen pullback `pullback f g`, whose
elements have no useful definitional description: pairs give elements, elements are determined by
their two projections, and the morphisms of `C` act on both components. For `C = SimplexCategoryᵒᵖ`
these are the simplices of a pullback of simplicial sets.

## Main declarations

* `CategoryTheory.FunctorToTypes.pullbackMk`: the element of `pullback f g` given by a compatible
  pair of elements.
* `CategoryTheory.FunctorToTypes.fst_app_pullbackMk`,
  `CategoryTheory.FunctorToTypes.snd_app_pullbackMk`: its two projections.
* `CategoryTheory.FunctorToTypes.fst_app_lift_app`,
  `CategoryTheory.FunctorToTypes.snd_app_lift_app`: the two projections of the image of an element
  under a morphism to the pullback.
* `CategoryTheory.FunctorToTypes.pullback_app_ext`: an element of `pullback f g` is determined by
  its two projections.
* `CategoryTheory.FunctorToTypes.lift_app_eq_pullbackMk`: the image of an element under a morphism
  to the pullback is the pair of its images.
* `CategoryTheory.FunctorToTypes.map_pullbackMk`: the morphisms of `C` act componentwise.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C] {X Y Z : C ⥤ Type w} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The value at `c` of the pullback square of `f` and `g` is a pullback square of types. -/
private lemma isPullback_app (f : X ⟶ Z) (g : Y ⟶ Z) (c : C) :
    IsPullback ((pullback.fst f g).app c) ((pullback.snd f g).app c) (f.app c) (g.app c) :=
  (IsPullback.of_hasPullback f g).map ((evaluation C (Type w)).obj c)

/-- The element at `c` of `pullback f g` given by an element `x` of `X.obj c` and an element `y` of
`Y.obj c` with the same image in `Z.obj c`. -/
noncomputable def pullbackMk {c : C} (x : X.obj c) (y : Y.obj c) (h : f.app c x = g.app c y) :
    (pullback f g).obj c :=
  (PullbackCone.IsLimit.equivPullbackObj (isPullback_app f g c).isLimit).symm ⟨(x, y), h⟩

@[simp]
lemma fst_app_pullbackMk {c : C} (x : X.obj c) (y : Y.obj c) (h : f.app c x = g.app c y) :
    (pullback.fst f g).app c (pullbackMk x y h) = x :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst (isPullback_app f g c).isLimit _

@[simp]
lemma snd_app_pullbackMk {c : C} (x : X.obj c) (y : Y.obj c) (h : f.app c x = g.app c y) :
    (pullback.snd f g).app c (pullbackMk x y h) = y :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd (isPullback_app f g c).isLimit _

/-- The first projection of the image of an element under `pullback.lift a b w` is its image
under `a`. -/
@[simp]
lemma fst_app_lift_app {W : C ⥤ Type w} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) {c : C}
    (x : W.obj c) : (pullback.fst f g).app c ((pullback.lift a b w).app c x) = a.app c x :=
  congr($(pullback.lift_fst a b w).app c x)

/-- The second projection of the image of an element under `pullback.lift a b w` is its image
under `b`. -/
@[simp]
lemma snd_app_lift_app {W : C ⥤ Type w} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) {c : C}
    (x : W.obj c) : (pullback.snd f g).app c ((pullback.lift a b w).app c x) = b.app c x :=
  congr($(pullback.lift_snd a b w).app c x)

/-- An element of `pullback f g` is determined by its two projections. -/
lemma pullback_app_ext {c : C} {x y : (pullback f g).obj c}
    (h₁ : (pullback.fst f g).app c x = (pullback.fst f g).app c y)
    (h₂ : (pullback.snd f g).app c x = (pullback.snd f g).app c y) : x = y :=
  Types.ext_of_isPullback (isPullback_app f g c) h₁ h₂

/-- The image of an element under `pullback.lift a b w` is the pair of its images under `a` and
`b`. -/
lemma lift_app_eq_pullbackMk {W : C ⥤ Type w} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) {c : C}
    (x : W.obj c) : (pullback.lift a b w).app c x =
      pullbackMk (a.app c x) (b.app c x) congr($(w).app c x) :=
  pullback_app_ext (by simp) (by simp)

/-- Equal pairs of elements give equal elements of the pullback. -/
lemma pullbackMk_congr {c : C} {x x' : X.obj c} {y y' : Y.obj c} (hx : x = x') (hy : y = y')
    (h : f.app c x = g.app c y) : pullbackMk x y h = pullbackMk x' y' (hx ▸ hy ▸ h) := by
  subst hx hy
  rfl

/-- The morphisms of `C` act componentwise on the elements of a pullback. -/
@[simp]
lemma map_pullbackMk {c d : C} (a : c ⟶ d) (x : X.obj c) (y : Y.obj c)
    (h : f.app c x = g.app c y) :
    (pullback f g).map a (pullbackMk x y h) = pullbackMk (X.map a x) (Y.map a y)
      (by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]) := by
  apply pullback_app_ext <;> simp [NatTrans.naturality_apply]

end CategoryTheory.FunctorToTypes
