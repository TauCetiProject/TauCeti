/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Component formulas for the currying adjunction on types

This module exports `@[simp]` component formulas for the unit and counit of Bhavik Mehta's
currying adjunction `CategoryTheory.Types.tensorProductAdjunction` from
`Mathlib.CategoryTheory.Monoidal.Closed.Types`.
-/

public section

universe u

namespace CategoryTheory.Types

open CategoryTheory

/-- Evaluate the unit component of `Types.tensorProductAdjunction A` on an element `x : X`. -/
@[simp]
theorem tensorProductAdjunction_unit_app (A X : Type u) (x : X) :
    dsimp% (Types.tensorProductAdjunction A).unit.app X x = TypeCat.ofHom fun a : A ↦ (a, x) :=
  rfl

/-- Evaluate the counit component of `Types.tensorProductAdjunction A` on a pair `p`. -/
@[simp]
theorem tensorProductAdjunction_counit_app (A X : Type u) (p : A × (A ⟶ X)) :
    dsimp% (Types.tensorProductAdjunction A).counit.app X p = p.2 p.1 :=
  rfl

end CategoryTheory.Types
