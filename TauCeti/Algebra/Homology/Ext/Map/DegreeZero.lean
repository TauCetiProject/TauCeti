/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact functors on `Ext` in degree zero

A fully faithful exact functor `F` between abelian categories induces a bijection
`Ext⁰(X, Y) ⟶ Ext⁰(F(X), F(Y))`
(`CategoryTheory.Abelian.Ext.mapExactFunctor_bijective_zero`): in degree `0` the map is
`F.map` on morphisms.
-/

public section

open CategoryTheory.Limits

universe w w' v v' u u'

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- A fully faithful exact functor is bijective on `Ext` classes of degree `0`. -/
theorem mapExactFunctor_bijective_zero (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Full] [F.Faithful] (X Y : C) :
    Function.Bijective (Ext.mapExactFunctor.{w, w'} F (X := X) (Y := Y) (n := 0)) := by
  rw [mapExactFunctor₀]
  exact homEquiv₀.symm.bijective.comp
    (Function.Bijective.comp ⟨F.map_injective, F.map_surjective⟩ homEquiv₀.bijective)

end CategoryTheory.Abelian.Ext
