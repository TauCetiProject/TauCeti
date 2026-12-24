/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Order.Interval.Finset.Basic

/-!
# Superincreasing families are strictly decreasing

A family in which each entry is larger than the sum of all entries with larger index is strictly
decreasing (`TauCeti.strictAnti_of_sum_Ioi_lt`). No sign hypothesis is needed: when every index has
only finitely many larger ones, such a family is automatically nonnegative.
-/

public section

namespace TauCeti

/-- A family in which each entry is larger than the sum of all entries with larger index is
strictly decreasing. Its entries are then nonnegative, since each index has only finitely many
larger ones. -/
theorem strictAnti_of_sum_Ioi_lt {ι M : Type*} [Preorder ι] [LocallyFiniteOrderTop ι]
    [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {x : ι → M}
    (hx : ∀ i, ∑ j ∈ Finset.Ioi i, x j < x i) : StrictAnti x := by
  -- Every entry is nonnegative, by induction from the larger indices down.
  have h0 (i : ι) : 0 ≤ x i := by
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      exact (Finset.sum_nonneg fun j hj ↦ ih j (Finset.mem_Ioi.1 hj)).trans (hx i).le
  exact fun i _ hij ↦ (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_Ioi.2 hij)).trans_lt (hx i)

end TauCeti
