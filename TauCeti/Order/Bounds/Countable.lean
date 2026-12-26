/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
import Mathlib.Order.Bounds.Basic

/-!
# Countably many bounds for a countable set

A linear order need not have a countable cofinal subset. Seen from a countable set `T`, however,
countably many upper bounds are enough: there is a countable set `D` such that the part of `T`
below any point is below some `d ∈ D`. So a property of the parts `T ∩ Iic x` which passes to
subsets holds for all `x` as soon as it holds for countably many of them.

## Main results

* `Set.Countable.exists_countable_forall_inter_Iic_subset_Iic` and its order dual
  `Set.Countable.exists_countable_forall_inter_Ici_subset_Ici`.
-/

public section

open Set

/-- For a countable set `T` in a linear order, there is a countable set `D` such that, for every
`x`, the elements of `T` below `x` are all below some `d ∈ D`. -/
@[to_dual
/-- For a countable set `T` in a linear order, there is a countable set `D` such that, for every
`x`, the elements of `T` above `x` are all above some `d ∈ D`. -/]
theorem Set.Countable.exists_countable_forall_inter_Iic_subset_Iic {α : Type*} [LinearOrder α]
    {T : Set α} (hT : T.Countable) :
    ∃ D : Set α, D.Countable ∧ ∀ x, ∃ d ∈ D, T ∩ Iic x ⊆ Iic d := by
  by_cases hb : BddAbove T
  · obtain ⟨M, hM⟩ := hb
    exact ⟨{M}, countable_singleton M, fun _ ↦ ⟨M, rfl, fun _ hs ↦ hM hs.1⟩⟩
  · refine ⟨T, hT, fun x ↦ ?_⟩
    obtain ⟨d, hdT, hxd⟩ := not_bddAbove_iff.1 hb x
    exact ⟨d, hdT, fun _ hs ↦ le_trans hs.2 hxd.le⟩
