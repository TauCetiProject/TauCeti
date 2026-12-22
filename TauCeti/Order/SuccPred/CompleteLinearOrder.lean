/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.SuccPred.Limit

/-!
# Limits as suprema of strictly increasing families

In a conditionally complete linear order, the supremum of a bounded strictly increasing family
without a last index is a successor limit. Mathlib's `exists_eq_ciSup_of_not_isSuccLimit` is the
general principle that a supremum that is not a successor limit is attained.

## Main results

* `StrictMono.isSuccLimit_ciSup`: the supremum of a bounded strictly increasing family, over a
  nonempty index type without a maximal element, is a successor limit.
-/

public section

/-- **The supremum of a bounded strictly increasing family is a successor limit**, when the index
type is nonempty and has no maximal element. -/
theorem StrictMono.isSuccLimit_ciSup {ι α : Type*} [Preorder ι] [NoMaxOrder ι] [Nonempty ι]
    [ConditionallyCompleteLinearOrder α] {f : ι → α} (hf : StrictMono f)
    (hb : BddAbove (Set.range f)) : Order.IsSuccLimit (⨆ i, f i) := by
  refine (isLUB_ciSup hb).isSuccLimit_of_notMem (Set.range_nonempty f) ?_
  -- the supremum is not attained: a later index has a larger value
  rintro ⟨i, hi⟩
  obtain ⟨j, hij⟩ := exists_gt i
  exact ((hf hij).trans_le (le_ciSup hb j)).ne hi
