/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.UpperLower

/-!
# Products of upper sets with sets of elements at least one

In an ordered monoid, multiplying an upper set by elements `≥ 1` stays inside the upper set.

## Main results

* `IsUpperSet.mul_subset_of_subset_Ici`, `IsUpperSet.add_subset_of_subset_Ici`: `S * T ⊆ S` for an
  upper set `S` and `T ⊆ Set.Ici 1`, and the additive form.
-/

public section

open scoped Pointwise

/-- Multiplying an upper set by a set of elements `≥ 1` gives a subset of the upper set. -/
@[to_additive /-- Adding a set of nonnegative elements to an upper set gives a subset of the upper
set. -/]
theorem IsUpperSet.mul_subset_of_subset_Ici {M : Type*} [MulOneClass M] [Preorder M]
    [MulLeftMono M] {S T : Set M} (hS : IsUpperSet S) (hT : T ⊆ Set.Ici 1) : S * T ⊆ S := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hS (le_mul_of_one_le_right' (hT hb)) ha
