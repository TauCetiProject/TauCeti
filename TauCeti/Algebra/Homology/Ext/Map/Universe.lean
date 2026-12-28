/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact functors on `Ext` and the universe of `Ext`

The `Ext` groups of an abelian category can be formed in any universe in which they are small, and
`CategoryTheory.Abelian.Ext.mapExactFunctor` takes the universes of its source and target
separately. The map induced by the identity functor therefore moves a class from one universe to
another, and this file shows that this does not change its image under an exact functor
(`CategoryTheory.Abelian.Ext.mapExactFunctor_mapExactFunctor_id`).
-/

public section

open CategoryTheory Limits

universe t t' w

namespace CategoryTheory.Abelian.Ext

variable {C : Type*} [Category* C] [Abelian C] {D : Type*} [Category* D] [Abelian D]
  [HasExt.{t} C] [HasExt.{t'} C] [HasExt.{w} D]

/-- Moving a class to an `Ext` group in another universe, by the map induced by the identity
functor, does not change its image under an exact functor. -/
@[simp]
lemma mapExactFunctor_mapExactFunctor_id (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {X Y : C} {n : ℕ} (e : Ext.{t} X Y n) :
    (e.mapExactFunctor.{t, t'} (𝟭 C)).mapExactFunctor.{t', w} F = e.mapExactFunctor.{t, w} F := by
  have h := mapExactFunctor_comp_mk₀_natTransApp e F.leftUnitor.hom
  rw [comp_mapExactFunctor.{t, t', w}] at h
  simpa using h

end CategoryTheory.Abelian.Ext
