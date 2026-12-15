/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Integer divisibility

`Int.eq_zero_of_infinite_dvd` shows that an integer with infinitely many natural divisors
is zero.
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

end Int
