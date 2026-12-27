/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Non-zero-divisors in linearly ordered rings

Multiplication on either side by an element at least one cannot decrease absolute
values. Such an element is a non-zero-divisor even when the ring has zero divisors.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

/-- In a linearly ordered ring, every element at least one is a non-zero-divisor. -/
theorem mem_nonZeroDivisors_of_one_le {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    {a : R} (ha : 1 ≤ a) : a ∈ R⁰ := by
  have h : 1 ≤ |a| := ha.trans (le_abs_self a)
  refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
  · intro r hr
    simpa only [← abs_mul, hr, abs_zero, abs_nonpos_iff] using
      le_mul_of_one_le_left (abs_nonneg r) h
  · intro r hr
    simpa only [← abs_mul, hr, abs_zero, abs_nonpos_iff] using
      le_mul_of_one_le_right (abs_nonneg r) h

end TauCeti
