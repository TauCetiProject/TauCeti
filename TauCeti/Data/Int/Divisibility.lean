/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Integer divisibility

`Int.eq_zero_of_infinite_dvd` shows that an integer with infinitely many natural divisors
is zero. `Int.eq_zero_of_dvd_mul_of_gcd_mul_abs_lt` shows that an integer `x` is zero if `n` divides
`k * x` and `gcd n k * |x| < |n|`.
-/

public section

namespace Int

/-- An integer divisible by every natural number in an infinite set is zero. -/
theorem eq_zero_of_infinite_dvd (z : ℤ) {s : Set ℕ} (hs : s.Infinite)
    (hdvd : ∀ n ∈ s, (n : ℤ) ∣ z) : z = 0 := by
  obtain ⟨n, hn, hlt⟩ := hs.exists_gt z.natAbs
  have habs : |z| < (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_lt.mpr hlt
  exact Int.eq_zero_of_abs_lt_dvd (hdvd n hn) habs

/-- If `n` divides `k * x` and `|x|` is less than `|n| / gcd n k`, then `x` is zero. For `k = 1`
this is `Int.eq_zero_of_abs_lt_dvd`. -/
theorem eq_zero_of_dvd_mul_of_gcd_mul_abs_lt {n k x : ℤ} (h : n ∣ k * x)
    (hx : Int.gcd n k * |x| < |n|) : x = 0 := by
  have h0 : (Int.gcd n k : ℤ) * x = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := |n|) ?_ (by rwa [abs_mul, Nat.abs_cast])
    rw [← Int.natCast_natAbs, Int.natAbs_dvd]
    exact Int.dvd_gcd_mul_iff_dvd_mul.mpr h
  refine (mul_eq_zero.mp h0).resolve_left fun hg ↦ ?_
  rw [hg, zero_mul, (Int.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp hg)).1, abs_zero] at hx
  exact lt_irrefl 0 hx

end Int
