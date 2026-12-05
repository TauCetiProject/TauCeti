/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# `Ext` in degree zero, as modules

In a `k`-linear abelian category `C`, Mathlib's `Ext X Y 0` is `Hom(X, Y)`, `k`-linearly
(`CategoryTheory.Abelian.Ext.linearEquiv₀`). This file packages that identification as an
isomorphism in `ModuleCat k` and records that it is natural in both variables, for the functor
`CategoryTheory.Abelian.linearExtFunctor k C 0 : Cᵒᵖ ⥤ C ⥤ ModuleCat k` on one side and the linear
Yoneda functors on the other. Mathlib's local cohomology (`localCohomology`) is the colimit of a
diagram of these functors.

## Main declarations

* `CategoryTheory.extZeroIso`: the isomorphism `Ext⁰(X, Y) ≅ Hom(X, Y)` of `k`-modules, sending a
  class to the morphism it represents (`CategoryTheory.extZeroIso_hom_apply`), with inverse
  `CategoryTheory.Abelian.Ext.mk₀` (`CategoryTheory.extZeroIso_inv_apply`).
* `CategoryTheory.extZeroIso_hom_naturality_left` and
  `CategoryTheory.extZeroIso_hom_naturality_right`: it is natural in both variables.
-/

public section

universe v u t

open CategoryTheory Limits Opposite Abelian

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]

section Ring

variable {k : Type t} [Ring k] [Linear k C]

/-- The isomorphism `Ext⁰(X, Y) ≅ Hom(X, Y)` of `k`-modules: Mathlib's `Ext.linearEquiv₀`, as an
isomorphism in `ModuleCat k`. -/
noncomputable def extZeroIso (X Y : C) :
    ModuleCat.of k (Ext.{v} X Y 0) ≅ ModuleCat.of k (X ⟶ Y) :=
  (Ext.linearEquiv₀ (R := k)).toModuleIso

/-- `Ext⁰(X, Y) ≅ Hom(X, Y)` sends a class to the morphism it represents. -/
@[simp]
theorem extZeroIso_hom_apply {X Y : C} (x : Ext.{v} X Y 0) :
    (extZeroIso (k := k) X Y).hom x = Ext.addEquiv₀ x :=
  (rfl)

/-- The inverse of `Ext⁰(X, Y) ≅ Hom(X, Y)` sends a morphism `f` to its class `Ext.mk₀ f`. -/
@[simp]
theorem extZeroIso_inv_apply {X Y : C} (f : X ⟶ Y) :
    (extZeroIso (k := k) X Y).inv f = Ext.mk₀ f :=
  (rfl)

end Ring

section CommRing

variable {k : Type t} [CommRing k] [Linear k C]

/-- The isomorphism `Ext⁰(X, Y) ≅ Hom(X, Y)` is natural in `X`: precomposition with `f : X' ⟶ X`
on `Hom(-, Y)` corresponds to the action of `linearExtFunctor k C 0` on `f`. -/
@[reassoc]
theorem extZeroIso_hom_naturality_left {X X' : C} (f : X' ⟶ X) (Y : C) :
    ((linearExtFunctor.{v} k C 0).map f.op).app Y ≫ (extZeroIso X' Y).hom =
      (extZeroIso X Y).hom ≫ ((linearYoneda k C).obj Y).map f.op := by
  ext x
  apply (Ext.mk₀_bijective X' Y).injective
  change Ext.mk₀ (Ext.addEquiv₀ ((Ext.mk₀ f).comp x (zero_add 0))) =
    Ext.mk₀ (f ≫ Ext.addEquiv₀ x)
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

/-- The isomorphism `Ext⁰(X, Y) ≅ Hom(X, Y)` is natural in `Y`: postcomposition with `g : Y ⟶ Y'`
on `Hom(X, -)` corresponds to the action of `linearExtFunctor k C 0` on `g`. -/
@[reassoc]
theorem extZeroIso_hom_naturality_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ((linearExtFunctor.{v} k C 0).obj (op X)).map g ≫ (extZeroIso X Y').hom =
      (extZeroIso X Y).hom ≫ ((linearCoyoneda k C).obj (op X)).map g := by
  ext x
  apply (Ext.mk₀_bijective X Y').injective
  change Ext.mk₀ (Ext.addEquiv₀ (x.comp (Ext.mk₀ g) (add_zero 0))) =
    Ext.mk₀ (Ext.addEquiv₀ x ≫ g)
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

end CommRing

end CategoryTheory
