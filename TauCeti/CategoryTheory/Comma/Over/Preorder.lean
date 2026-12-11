/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The lower interval `Over U` of a preordered set

For an element `U` of a preordered set `P`, the category `Over U` is the lower interval of `U`.
This file records that the forgetful functor `Over.forget U` is full, so fully faithful.

## Main results

* `TauCeti.CategoryTheory.full_overForget`: `Over.forget U` is full.
-/

public section

open CategoryTheory

namespace TauCeti.CategoryTheory

universe u

/-- In a preordered set, the forgetful functor from the lower interval `Over U` is full. -/
instance full_overForget {P : Type u} [Preorder P] (U : P) : (Over.forget U).Full where
  map_surjective f := ⟨Over.homMk f (Subsingleton.elim _ _), rfl⟩

end TauCeti.CategoryTheory
