/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Presentation
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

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
    P.presentedGroupEquiv (PresentedGroup.mk P.rel w) = P.lift w := by
  -- The presented-group projection is the quotient projection by the normal closure.
  change ((QuotientGroup.quotientMulEquivOfEq P.ker_lift.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective P.lift P.lift_surjective))
      (QuotientGroup.mk w) = _
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  exact TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk P.lift P.lift_surjective w

/-- The equivalence associated to a group presentation sends each presented generator to
the corresponding element of the generating family. -/
@[simp]
theorem Group.Presentation.presentedGroupEquiv_of {Γ I : Type*} [Group Γ]
    (P : Group.Presentation Γ I) (i : I) :
    P.presentedGroupEquiv (PresentedGroup.of i) = P.val i := by
  rw [PresentedGroup.of, P.presentedGroupEquiv_mk, FreeGroup.lift_apply_of]
