/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

/-!
# Truncated binomial expansions

For commuting elements `x` and `y` of a ring, `(x + y) ^ m` agrees modulo `x ^ n` with the part
`∑_{k < n} C(m, k) x ^ k y ^ (m - k)` of its binomial expansion. In a commutative ring, the case
`y = 1` expands the powers of an element `q` that is congruent to `1` modulo `h` and is known modulo
a power of `h`; the second-order case is recorded.

## Main results

* `Commute.pow_dvd_add_pow_sub_sum`: `x ^ n` divides
  `(x + y) ^ m - ∑_{k < n} C(m, k) x ^ k y ^ (m - k)` when `x` and `y` commute.
* `TauCeti.pow_three_dvd_pow_sub`: if `q ≡ 1 + x h + y h²` modulo `h³`, then
  `q ^ m ≡ 1 + m x h + (m y + C(m, 2) x²) h²` modulo `h³`.
-/

public section

open Finset

/-- **The truncated binomial expansion**: if `x` and `y` commute in a ring, then `x ^ n` divides the
difference of `(x + y) ^ m` and the terms of its binomial expansion of degree less than `n`
in `x`. -/
theorem Commute.pow_dvd_add_pow_sub_sum {R : Type*} [Ring R] {x y : R} (h : Commute x y)
    (n m : ℕ) :
    x ^ n ∣ (x + y) ^ m - ∑ k ∈ range n, x ^ k * y ^ (m - k) * (m.choose k : R) := by
  have hsum : (x + y) ^ m =
      ∑ k ∈ range (n + (m + 1)), x ^ k * y ^ (m - k) * (m.choose k : R) := by
    rw [h.add_pow]
    refine sum_subset (range_mono (Nat.le_add_left _ _)) fun k _ hk ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]
  rw [hsum, sum_range_add, add_sub_cancel_left]
  refine dvd_sum fun k _ ↦ ?_
  rw [pow_add, mul_assoc, mul_assoc]
  exact dvd_mul_right _ _

namespace TauCeti

/-- **The second-order expansion of a power**: in a commutative ring, if `q ≡ 1 + x h + y h²`
modulo `h³`, then `q ^ m ≡ 1 + m x h + (m y + C(m, 2) x²) h²` modulo `h³`. -/
theorem pow_three_dvd_pow_sub {R : Type*} [CommRing R] {h q x y : R}
    (hq : h ^ 3 ∣ q - (1 + x * h + y * h ^ 2)) (m : ℕ) :
    h ^ 3 ∣ q ^ m - (1 + m * x * h + (m * y + m.choose 2 * x ^ 2) * h ^ 2) := by
  obtain ⟨s, hs⟩ := hq
  -- Expand at `q - 1 = h u`; only the terms of degree less than `3` in `q - 1` contribute.
  set u := x + y * h + s * h ^ 2 with hu
  have hqu : q = h * u + 1 := by rw [hu]; linear_combination hs
  obtain ⟨r, hr⟩ := (Commute.one_right (h * u)).pow_dvd_add_pow_sub_sum 3 m
  rw [← hqu] at hr
  simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_pow, pow_zero, pow_one, mul_one, zero_add] at hr
  refine ⟨u ^ 3 * r + m * s + m.choose 2 * ((y + s * h) * (u + x)), ?_⟩
  linear_combination hr + (m * h + m.choose 2 * h ^ 2 * (u + x)) * hu

end TauCeti
