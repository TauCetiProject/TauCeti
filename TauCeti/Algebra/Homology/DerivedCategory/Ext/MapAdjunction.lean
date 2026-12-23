/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# The adjunction bijection on `Ext` classes in the image of the left adjoint

Let `adj : F ⊣ G` be an adjunction between exact functors of abelian categories. Mathlib's
`CategoryTheory.Adjunction.extEquiv` identifies `Ext (F X) Y n` with `Ext X (G Y) n`. This file
computes it on the image of an `Ext` class under `F`: for `e : Ext X Y n`, the class
`F e : Ext (F X) (F Y) n` corresponds to `e` followed by the unit `Y ⟶ G (F Y)`
(`CategoryTheory.Adjunction.extEquiv_mapExactFunctor`), as in degree zero, where a morphism
`F f` corresponds to `f ≫ η_Y`.

For extension and restriction of scalars along a ring map `R → S`, this says that the class in
`Ext_S(S ⊗ X, S ⊗ Y)` obtained by tensoring with `S` corresponds to the class
`Ext_R(X, Y) → Ext_R(X, S ⊗ Y)` obtained by composing with `y ↦ 1 ⊗ y`.
-/

public section

namespace CategoryTheory.Adjunction

open Abelian Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt C] [HasExt D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The adjunction bijection `Ext (F X) (F Y) n ≃ Ext X (G (F Y)) n` sends the image `F e` of a
class `e : Ext X Y n` to `e` followed by the unit `Y ⟶ G (F Y)`. -/
theorem extEquiv_mapExactFunctor (adj : F ⊣ G) {X Y : C} {n : ℕ} (e : Ext X Y n) :
    adj.extEquiv (e.mapExactFunctor F) = e.comp (Ext.mk₀ (adj.unit.app Y)) (add_zero n) := by
  rw [extEquiv_apply, ← Ext.comp_mapExactFunctor]
  have h := e.mapExactFunctor_comp_mk₀_natTransApp adj.unit
  rw [Ext.id_mapExactFunctor] at h
  exact h.symm

end CategoryTheory.Adjunction
