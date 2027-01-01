/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact functors on `Ext` in degree zero

In degree `0` the map `Ext⁰(X, Y) ⟶ Ext⁰(F(X), F(Y))` induced by an exact functor `F` between
abelian categories is `F.map` on morphisms, so bijectivity on `Ext⁰(X, Y)` is equivalent to
bijectivity on `Hom(X, Y)` (`CategoryTheory.Functor.mapExtAddHom_zero_bijective_iff`). In
particular, a fully faithful exact functor induces a bijection on `Ext⁰(X, Y)`
(`CategoryTheory.Abelian.Ext.mapExactFunctor_bijective_zero`).
-/

public section

open CategoryTheory.Limits

universe w w' v v' u u'

namespace CategoryTheory.Functor

open CategoryTheory.Abelian

/-- Bijectivity of an exact functor on `Ext⁰(X, Y)` is equivalent to bijectivity on `Hom(X, Y)`. -/
theorem mapExtAddHom_zero_bijective_iff {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} C] [HasExt.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X Y : C) :
    Function.Bijective (F.mapExtAddHom.{w, w'} X Y 0) ↔
      Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  rw [mapExtAddHom_coe, Ext.mapExactFunctor₀,
    Ext.homEquiv₀.symm.bijective.of_comp_iff',
    Ext.homEquiv₀.bijective.of_comp_iff]

end CategoryTheory.Functor

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- A fully faithful exact functor is bijective on `Ext` classes of degree `0`. -/
theorem mapExactFunctor_bijective_zero (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Full] [F.Faithful] (X Y : C) :
    Function.Bijective (Ext.mapExactFunctor.{w, w'} F (X := X) (Y := Y) (n := 0)) := by
  rw [← Functor.mapExtAddHom_coe]
  exact (F.mapExtAddHom_zero_bijective_iff X Y).2 ⟨F.map_injective, F.map_surjective⟩

end CategoryTheory.Abelian.Ext
