/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Fixed points of permutations of a finite type

A permutation of a finite type `α` fixes `card α - #g.support` points
(`Equiv.Perm.natCard_fixedBy`). In particular a transposition fixes `card α - 2` points and a
three-cycle `card α - 3` points. These are the values of the permutation character of
`Equiv.Perm α` on `α`, stated with `MulAction.fixedBy`. Mathlib's `Equiv.Perm.card_fixedPoints`
gives the same count for `Function.fixedPoints` in terms of `cycleType.sum`.
-/

public section

open MulAction
open scoped Finset

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation of a finite type fixes as many points as lie outside its support. -/
theorem natCard_fixedBy (g : Perm α) :
    Nat.card (fixedBy α g) = Fintype.card α - #g.supportFinset := by
  have h : (fixedBy α g).toFinset = g.supportFinsetᶜ := by
    ext x
    simp [Perm.smul_def]
  rw [Nat.card_eq_card_toFinset, h, Finset.card_compl]

/-- A transposition of a finite type `α` fixes `card α - 2` points. -/
theorem IsSwap.natCard_fixedBy {g : Perm α} (hg : g.IsSwap) :
    Nat.card (fixedBy α g) = Fintype.card α - 2 := by
  rw [Perm.natCard_fixedBy, card_supportFinset_eq_two.2 hg]

/-- A three-cycle of a finite type `α` fixes `card α - 3` points. -/
theorem IsThreeCycle.natCard_fixedBy {g : Perm α} (hg : g.IsThreeCycle) :
    Nat.card (fixedBy α g) = Fintype.card α - 3 := by
  rw [Perm.natCard_fixedBy, hg.card_supportFinset]

end Equiv.Perm
