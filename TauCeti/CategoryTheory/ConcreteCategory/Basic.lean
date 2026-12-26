/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Elementwise

/-!
# Basic lemmas for concrete categories

Elementwise and pointwise properties of morphisms and functors in a concrete category.

## Main results

* `CategoryTheory.Functor.map_comp_eq_of_apply_eq`: functorial composition out of a concrete
  category can be checked pointwise on the underlying functions, even when the morphisms have
  different presentations.
* `CategoryTheory.Functor.map_apply_heq`: a functor into a concrete category applies
  heterogeneously equal morphisms to heterogeneously equal elements with heterogeneously equal
  results, the elementwise form of `CategoryTheory.Functor.map_heq`.
* `CategoryTheory.Functor.map_inv_apply_eq_iff`: for a functor into a concrete category, the image
  of the inverse of an isomorphism sends `y` to `x` if and only if the image of the isomorphism
  sends `x` to `y`.
* `TauCeti.eqToHom_apply_heq`: applying the transport morphism `eqToHom h` along an equality
  `h : X = Y` of objects in a concrete category preserves elements up to heterogeneous equality.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]

/-- A functor from a concrete category maps pointwise-equal composites to equal morphisms. -/
lemma map_comp_eq_of_apply_eq {D : Type u} [Category.{v} D]
    (F : C ⥤ D) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) (h : A ⟶ E) (hfg : ∀ x, g (f x) = h x) :
    F.map f ≫ F.map g = F.map h := by
  rw [← F.map_comp]
  exact congrArg F.map (ConcreteCategory.ext_apply fun x ↦ (comp_apply f g x).trans (hfg x))

/-- A functor into a concrete category applies morphisms which agree up to equalities of their
end points to elements which agree up to the equality of the sources, and the results agree up to
the equality of the targets. This is the elementwise form of `CategoryTheory.Functor.map_heq`. -/
theorem map_apply_heq {B : Type*} [Category* B] (F : B ⥤ C) {X Y X' Y' : B}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hX : X = X') (hY : Y = Y') (hf : f ≍ f')
    {x : ToType (F.obj X)} {x' : ToType (F.obj X')} (hx : x ≍ x') :
    F.map f x ≍ F.map f' x' := by
  subst hX hY
  cases hf
  cases hx
  rfl

/-- For a functor `F` into a concrete category and an isomorphism `e`, the image of `e.inv` sends
`y` to `x` if and only if the image of `e.hom` sends `x` to `y`. -/
theorem map_inv_apply_eq_iff {B : Type*} [Category* B] (F : B ⥤ C) {X Y : B} (e : X ≅ Y)
    {x : ToType (F.obj X)} {y : ToType (F.obj Y)} : F.map e.inv y = x ↔ F.map e.hom x = y := by
  constructor
  · rintro rfl
    exact (F.mapIso e).inv_hom_id_apply y
  · rintro rfl
    exact (F.mapIso e).hom_inv_id_apply x

end CategoryTheory.Functor

namespace TauCeti

/-- Applying the transport morphism `eqToHom h` along an equality `h : X = Y` of objects in a
concrete category preserves elements up to heterogeneous equality. -/
@[simp]
theorem eqToHom_apply_heq {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {X Y : C} (h : X = Y) (x : ToType X) :
    (eqToHom h) x ≍ x := by
  subst h
  simp

end TauCeti
