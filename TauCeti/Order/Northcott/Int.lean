/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Northcott.Basic
public import Mathlib.Data.Int.Interval

/-!
# Northcott functions on the integers

The inclusive height cutoff for the absolute value on the integers gives a symmetric interval,
allowing signed parameters such as discriminants to be counted with a single height bound. In
addition, for every element `c` of a nontrivial archimedean ring `R` whose order is compatible with
addition and satisfies `0 ≤ 1`, the quadratic function `k ↦ c + k²` on `ℤ` is Northcott
(`TauCeti.northcott_const_add_sq`).
-/

public section

/-- The absolute value on the integers has finite sublevel sets. -/
instance Int.instNorthcottNatAbs : Northcott Int.natAbs where
  finite_le n := by
    refine (Set.finite_Icc (-(n : ℤ)) n).subset fun d (hd : d.natAbs ≤ n) ↦ ?_
    exact ⟨by omega, by omega⟩

namespace TauCeti

/-- At a natural cutoff, the integers of bounded absolute value form the interval `[-n, n]`. -/
@[simp]
theorem normLE_natAbs_natCast (n : ℕ) :
    normLE Int.natAbs (n : ℝ) = Finset.Icc (-(n : ℤ)) n := by
  ext d
  rw [mem_normLE_natCast, Finset.mem_Icc]
  omega

/-- For every `c` in a nontrivial archimedean ring `R` whose order is compatible with addition and
satisfies `0 ≤ 1`, only finitely many integers `k` have `c + k² ≤ b`. -/
theorem northcott_const_add_sq {R : Type*} [Ring R] [PartialOrder R] [AddLeftMono R]
    [ZeroLEOneClass R] [Nontrivial R] [Archimedean R] (c : R) :
    Northcott fun k : ℤ ↦ c + (k : R) ^ 2 where
  finite_le b := by
    have : CharZero R := AddMonoidWithOne.toCharZero
    refine (finite_setOf_natCast_le Int.natAbs (b - c)).subset fun k (hk : c + (k : R) ^ 2 ≤ b) ↦ ?_
    have hsq : (k.natAbs : R) ≤ (k : R) ^ 2 := by
      simpa only [Int.cast_natCast, Int.cast_pow] using
        (Int.cast_le (R := R)).2 (Int.natAbs_le_self_sq k)
    exact hsq.trans (le_sub_iff_add_le'.2 hk)

end TauCeti
