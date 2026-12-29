/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# The stabilizer of a subgroup viewed as a finset

Mathlib's `MulAction.stabilizer_subgroup` says that a subgroup `H` of `G`, viewed as a set, has
stabilizer `H` under left translation. This file has the version for finsets, for a finite group
`G`.

## Main results

* `MulAction.stabilizer_filter_mem`: the finset of the elements of a subgroup `H` has stabilizer
  `H` under left translation.
-/

public section

open scoped Pointwise

namespace MulAction

/-- A subgroup `H` of a finite group, as a finset, has stabilizer `H` under left translation. This
is `MulAction.stabilizer_subgroup` for finsets. -/
@[to_additive (attr := simp) /-- An additive subgroup `H` of a finite additive group, as a finset,
has stabilizer `H` under left translation. This is `AddAction.stabilizer_addSubgroup` for
finsets. -/]
theorem stabilizer_filter_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] : stabilizer G (Finset.univ.filter (· ∈ H)) = H := by
  rw [← stabilizer_coe_finset, Finset.coe_filter_univ]
  exact stabilizer_subgroup H

end MulAction
