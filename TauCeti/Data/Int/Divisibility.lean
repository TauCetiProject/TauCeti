/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Integer divisibility

`Int.eq_zero_of_infinite_dvd` shows that an integer with infinitely many natural divisors
is zero, and `Finset.exists_pos_forall_dvd` gives a positive natural common multiple of the
nonzero elements of a finite set of integers.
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

namespace Finset

/-- Every finite set of integers has a positive natural common multiple of its nonzero elements. -/
theorem exists_pos_forall_dvd (s : Finset ℤ) :
    ∃ n : ℕ, 0 < n ∧ ∀ k ∈ s, k ≠ 0 → k ∣ (n : ℤ) := by
  classical
  exact ⟨∏ k ∈ s with k ≠ 0, k.natAbs,
    Finset.prod_pos fun _ hk => Int.natAbs_pos.2 (Finset.mem_filter.1 hk).2,
    fun k hk h0 => Int.natAbs_dvd_natAbs.1 <|
      Finset.dvd_prod_of_mem Int.natAbs (Finset.mem_filter.2 ⟨hk, h0⟩)⟩

end Finset
