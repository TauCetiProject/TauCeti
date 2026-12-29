/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Presentation

/-!
# Limit presentations

## Main results

* `CategoryTheory.Limits.LimitPresentation.π_app_comp_eqToHom`: equal limit presentations have the
  same projections.
-/

public section

namespace CategoryTheory.Limits.LimitPresentation

variable {C J : Type*} [Category* C] [Category* J] {X : C}

/-- Equal limit presentations have the same projections. -/
theorem π_app_comp_eqToHom {P Q : LimitPresentation J X} (h : P = Q) (j : J) :
    P.π.app j ≫ eqToHom (by rw [h]) = Q.π.app j := by
  subst h
  exact Category.comp_id _

end CategoryTheory.Limits.LimitPresentation
