/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Presentation

/-!
# Group presentations as data

The equivalence associated to a group presentation evaluates a presented word at the given
generating family of the group.
-/

public section

/-- The equivalence associated to a group presentation sends the class of a word to its value
in the group. -/
@[simp]
theorem Group.Presentation.presentedGroupEquiv_mk {Γ I : Type*} [Group Γ]
    (P : Group.Presentation Γ I) (w : FreeGroup I) :
    P.presentedGroupEquiv (PresentedGroup.mk P.rel w) = P.lift w := (rfl)
