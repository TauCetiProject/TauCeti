/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Find
import TauCeti.Data.Nat.FindGreatest

/-!
# Telescoping up to the last grid point at or before a point

Let `u 0 ≤ ⋯ ≤ u k` be a grid and `ξ` a point. The indices `i < k` with `u (i + 1) ≤ ξ` form an
initial segment (`MonotoneOn.filter_range_eq_range_findGreatest`), so the successive differences of
a function `F` at these indices telescope: together with `F 0` they add up to the value of `F` at
the last index `i ≤ k` with `u i ≤ ξ` (`MonotoneOn.add_sum_ite_sub_eq`, with multiplicative form
`MonotoneOn.mul_prod_ite_div_eq`). This writes a function that is constant between the points of a
grid as its initial value plus jumps.
-/

public section

/-- Along a grid `u 0 ≤ ⋯ ≤ u k`, the initial value of `F` times the quotients `F (i + 1) / F i`
over the `i < k` with `u (i + 1) ≤ ξ` is the value of `F` at the last index `i ≤ k` with `u i ≤ ξ`,
and the initial value if there is none. -/
@[to_additive /-- Along a grid `u 0 ≤ ⋯ ≤ u k`, the initial value of `F` plus the increments
`F (i + 1) - F i` over the `i < k` with `u (i + 1) ≤ ξ` is the value of `F` at the last index
`i ≤ k` with `u i ≤ ξ`, and the initial value if there is none. -/]
theorem MonotoneOn.mul_prod_ite_div_eq {α M : Type*} [Preorder α] [DecidableLE α] [CommGroup M]
    {u : ℕ → α} {k : ℕ} (hu : MonotoneOn u (Set.Iic k)) (F : ℕ → M) (ξ : α) :
    F 0 * ∏ i ∈ Finset.range k, (if u (i + 1) ≤ ξ then F (i + 1) / F i else 1) =
      F (Nat.findGreatest (fun i ↦ u i ≤ ξ) k) := by
  rw [← Finset.prod_filter, hu.filter_range_eq_range_findGreatest, ← Finset.eq_prod_range_div]
