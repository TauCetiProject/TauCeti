/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Pow

/-!
# The term `n p (1 - p) ^ (n - 1)` is at most one

In an ordered ring, `n p (1 - p) ^ (n - 1) ≤ 1` for every `p ≤ 1`
(`TauCeti.natCast_mul_mul_one_sub_pow_le_one`). For `0 ≤ p ≤ 1` the left side is the probability of
exactly one success in `n` independent trials with success probability `p`. The bound holds for
every `n`, also when `n p` is large, and is used for moments of vertex counts of random graphs.
-/

public section

namespace TauCeti

/-- For `p ≤ 1`, the term `n p (1 - p) ^ (n - 1)` is at most `1`. For `0 ≤ p ≤ 1` this is the
probability of exactly one success in `n` independent trials. -/
theorem natCast_mul_mul_one_sub_pow_le_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {p : R} (hp : p ≤ 1) (n : ℕ) : n * p * (1 - p) ^ (n - 1) ≤ 1 := by
  have hr : 0 ≤ 1 - p := sub_nonneg.2 hp
  have h := pow_add_mul_le_add_pow hr (b := p)
    (by rw [two_mul, add_assoc, sub_add_cancel]; exact add_nonneg hr zero_le_one) n
  rw [sub_add_cancel, one_pow, mul_right_comm] at h
  exact (le_add_of_nonneg_left (pow_nonneg hr n)).trans h

end TauCeti
