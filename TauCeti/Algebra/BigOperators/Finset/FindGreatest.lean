/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Telescoping up to the last index before a point

Let `u` be a monotone sequence and `ξ` a point. The indices `i < k` with `u (i + 1) ≤ ξ` form an
initial segment, so the successive differences of a function `F` at these indices telescope:
together with `F 0` they add up to the value of `F` at the last index `i ≤ k` with `u i ≤ ξ`
(`Monotone.add_sum_ite_sub_eq`, with multiplicative form `Monotone.mul_prod_ite_div_eq`). This
writes a function that is constant between the points of a grid as its initial value plus jumps.
-/

public section

/-- Along a monotone sequence `u`, the initial value of `F` times the quotients
`F (i + 1) / F i` over the `i < k` with `u (i + 1) ≤ ξ` is the value of `F` at the last index
`i ≤ k` with `u i ≤ ξ`, and the initial value if there is none. -/
@[to_additive /-- Along a monotone sequence `u`, the initial value of `F` plus the increments
`F (i + 1) - F i` over the `i < k` with `u (i + 1) ≤ ξ` is the value of `F` at the last index
`i ≤ k` with `u i ≤ ξ`, and the initial value if there is none. -/]
theorem Monotone.mul_prod_ite_div_eq {α M : Type*} [Preorder α] [DecidableLE α] [CommGroup M]
    {u : ℕ → α} (hu : Monotone u) (F : ℕ → M) (ξ : α) (k : ℕ) :
    F 0 * ∏ i ∈ Finset.range k, (if u (i + 1) ≤ ξ then F (i + 1) / F i else 1) =
      F (Nat.findGreatest (fun i ↦ u i ≤ ξ) k) := by
  have hfilter : {i ∈ Finset.range k | u (i + 1) ≤ ξ} =
      Finset.range (Nat.findGreatest (fun i ↦ u i ≤ ξ) k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h ↦ Nat.le_findGreatest h.1 h.2, fun h ↦ ⟨h.trans_le (Nat.findGreatest_le k), ?_⟩⟩
    exact (hu h).trans (Nat.findGreatest_of_ne_zero (P := fun i ↦ u i ≤ ξ) rfl (by omega))
  rw [← Finset.prod_filter, hfilter, ← Finset.eq_prod_range_div]
