/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Northcott.Basic
public import Mathlib.Data.Int.Interval

/-!
# Integers ordered by absolute value

The inclusive height cutoff for the absolute value on the integers gives a symmetric interval.
This allows counting signed parameters, such as discriminants, with a single height bound.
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

end TauCeti
