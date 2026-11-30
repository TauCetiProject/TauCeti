/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith

/-!
# Inequalities in ordered rings

For `0 ≤ c` and `1 ≤ p` in a linearly ordered commutative ring, a lower bound `-c < a * p` gives
`-c < a`, since multiplying a negative `a` by `p ≥ 1` only decreases it. With `c` the dimension
of the space, this is the exponent step showing that a power `‖x‖ ^ a` which is locally `Lᵖ` is
also locally integrable.

## Main results

* `TauCeti.ite_inv_zpow_ite_mul_pos`: nonzero rescaling of a nonzero scalar preserves its
  sign-dependent group power when negative scaling inverts the base.
* `TauCeti.neg_lt_of_neg_lt_mul`: `-c < a` from `-c < a * p` for `0 ≤ c` and `1 ≤ p`.
-/

public section

namespace TauCeti

/-- Nonzero rescaling preserves the group power with exponent `-1` for positive values and `1`
for negative values, provided negative rescaling inverts the group element. -/
theorem ite_inv_zpow_ite_mul_pos {S G : Type*} [Ring S] [LinearOrder S] [IsStrictOrderedRing S]
    [Group G] {v r : S} (hv : v ≠ 0) (hr : r ≠ 0) (g : G) :
    (if 0 < r then g else g⁻¹) ^ (if 0 < r * v then -1 else 1 : ℤ) =
      g ^ (if 0 < v then -1 else 1 : ℤ) := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · rcases lt_or_gt_of_ne hv with hvneg | hvpos
    · simp [hneg.not_gt, hvneg.not_gt, mul_pos_of_neg_of_neg hneg hvneg]
    · simp [hneg.not_gt, hvpos, (mul_neg_of_neg_of_pos hneg hvpos).not_gt]
  · simp [hpos, mul_pos_iff_of_pos_left hpos]

/-- For `c ≥ 0` and `p ≥ 1`, the condition `a p > -c` implies `a > -c`, since multiplying a
negative `a` by `p` only decreases it. With `c` the dimension of the space: when `‖x‖ ^ a` is
locally `Lᵖ`, it is also locally integrable. -/
theorem neg_lt_of_neg_lt_mul {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {a p c : α} (hc : 0 ≤ c) (hp : 1 ≤ p) (h : -c < a * p) : -c < a := by
  nlinarith

end TauCeti
