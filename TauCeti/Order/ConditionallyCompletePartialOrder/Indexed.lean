/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

/-!
# Suprema of truncated monotone families

In a conditionally complete partial order, replacing the values of a monotone family above an
index `j`, and at indices incomparable to `j`, by a value at most its value at `j` leaves that
value as the supremum (`Monotone.ciSup_ite_le_eq`): the truncated family attains its greatest
value at `j`.
-/

public section

open Set

/-- Replacing the values of a monotone family `z` at every index `i` with `¬i ≤ j` by a value
`t ≤ z j` leaves `z j` as the supremum. -/
theorem Monotone.ciSup_ite_le_eq {ι α : Type*} [Preorder ι] [DecidableLE ι]
    [ConditionallyCompletePartialOrderSup α] {z : ι → α} (hz : Monotone z) {j : ι} {t : α}
    (ht : t ≤ z j) : ⨆ i, (if i ≤ j then z i else t) = z j := by
  refine IsGreatest.csSup_eq ⟨⟨j, by simp⟩, forall_mem_range.2 fun i ↦ ?_⟩
  split_ifs with hi
  exacts [hz hi, ht]
