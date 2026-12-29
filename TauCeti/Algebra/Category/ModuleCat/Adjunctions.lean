/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# The counit of the free-forgetful adjunction for modules

The composite of `(ModuleCat.free R).map φ` with the counit of the adjunction `ModuleCat.adj R` is
the linear map `ModuleCat.freeDesc φ` with values `φ` on the generators.
-/

public section

universe u

open CategoryTheory

namespace ModuleCat

variable {R : Type u} [Ring R] {M : ModuleCat.{u} R}

/-- The linear map out of the free module with given values `φ` on the generators, as a composite
with the counit of the free-forgetful adjunction. -/
@[reassoc (attr := simp)]
lemma free_map_comp_adj_counit_app {X : Type u} (φ : X ⟶ (forget (ModuleCat R)).obj M) :
    (free R).map φ ≫ (adj R).counit.app M = freeDesc φ := by
  refine ((adj R).homEquiv_counit (g := φ)).symm.trans ?_
  simp

end ModuleCat
