/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Absolute deviations of an indicator function

For `0 ≤ y ≤ 1`, the deviation `|𝟙_s x - y|` of an indicator from `y` is `1 - y` on `s` and `y`
off `s` (`Set.abs_indicator_one_sub_of_mem_Icc`).
-/

public section

namespace Set

variable {α R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [One R]

/-- For `0 ≤ y ≤ 1`, `|𝟙_s x - y|` is `1 - y` on `s` and `y` off `s`. -/
theorem abs_indicator_one_sub_of_mem_Icc (s : Set α) (x : α) [Decidable (x ∈ s)] {y : R}
    (hy : y ∈ Icc 0 1) :
    |s.indicator 1 x - y| = if x ∈ s then 1 - y else y := by
  by_cases hx : x ∈ s
  · simp [hx, abs_of_nonneg (sub_nonneg.2 hy.2)]
  · simp [hx, abs_of_nonneg hy.1]

end Set
