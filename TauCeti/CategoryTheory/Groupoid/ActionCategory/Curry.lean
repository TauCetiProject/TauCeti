/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action

/-!
# Uncurrying a functor on the action groupoid

Currying records the image of the arrow ending at each point. Uncurrying recovers the functor
because every arrow in the action groupoid is of this form.
-/

public section

namespace CategoryTheory.ActionCategory

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- Uncurrying `curry F` with the law `curry_apply_right` recovers the original functor `F`. -/
@[simp]
theorem uncurry_curry (F : ActionCategory G X ⥤ SingleObj H) :
    uncurry (curry F) (curry_apply_right _) = F := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro a b f
  cases f using ActionCategory.cases
  simp

end CategoryTheory.ActionCategory
