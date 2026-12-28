/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Extending maps into an algebra along the unit

A map `φ : Y ⟶ X` into the underlying object of an algebra for a monad `T` extends along the unit
`Y ⟶ T Y` to the map of algebras given by `T φ` followed by the structure map of `X`. This file
records that identity, and its dual for coalgebras of a comonad.
-/

public section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The unit followed by the extension to `T Y` of a map `φ : Y ⟶ X` into an algebra is `φ`. -/
@[to_dual (attr := reassoc) a_comp_map_comp_ε_app /-- The coextension to `T Y` of a map `φ : X ⟶ Y`
out of a coalgebra, followed by the counit, is `φ`. -/, simp]
lemma Monad.Algebra.η_app_comp_map_comp_a {T : Monad C} (X : T.Algebra) {Y : C} (φ : Y ⟶ X.A) :
    dsimp% T.η.app Y ≫ T.map φ ≫ X.a = φ := by
  rw [← T.unit_naturality_assoc, X.unit, Category.comp_id]

-- The duals `a_comp_map_comp_ε_app` and `a_comp_map_comp_ε_app_assoc` are not `simp` lemmas: their
-- left-hand sides are not in simp-normal form, since `NatTrans.naturality` rewrites
-- `T.map φ ≫ T.ε.app Y` to `T.ε.app X.A ≫ φ`, after which `Comonad.Coalgebra.counit_assoc` applies.
attribute [simp] Monad.Algebra.η_app_comp_map_comp_a_assoc

end CategoryTheory
