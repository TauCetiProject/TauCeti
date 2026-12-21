/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Superincreasing families are strictly decreasing

A family in which each entry is larger than the sum of all entries with larger index is strictly
decreasing (`strictAnti_of_sum_Ioi_lt`). No sign hypothesis is needed: when every index has only
finitely many larger ones, such a family is automatically nonnegative.
-/

public section

/-- A family in which each entry is larger than the sum of all entries with larger index is
strictly decreasing. Its entries are then nonnegative, since each index has only finitely many
larger ones. -/
theorem strictAnti_of_sum_Ioi_lt {ι M : Type*} [Preorder ι] [LocallyFiniteOrderTop ι]
    [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {x : ι → M}
    (hx : ∀ i, ∑ j ∈ Finset.Ioi i, x j < x i) : StrictAnti x := by
  -- Every entry is nonnegative, by strong induction on the number of larger indices.
  have h0 : ∀ n i, (Finset.Ioi i).card = n → 0 ≤ x i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      refine (Finset.sum_nonneg fun j hj ↦ ih _ ?_ j rfl).trans (hx i).le
      have hij := Finset.mem_Ioi.1 hj
      exact hi ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        fun k hk ↦ Finset.mem_Ioi.2 (hij.trans (Finset.mem_Ioi.1 hk))).2 ⟨j, hj, by simp⟩)
  exact fun i _ hij ↦ (Finset.single_le_sum (fun j _ ↦ h0 _ j rfl)
    (Finset.mem_Ioi.2 hij)).trans_lt (hx i)
