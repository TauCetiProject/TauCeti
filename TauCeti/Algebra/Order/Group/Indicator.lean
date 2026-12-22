/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Order.Interval.Set.Defs

/-!
# Bounds on the indicator of a set with value one

In an ordered type with `0 ≤ 1`, the indicator `s.indicator 1` of a set `s` takes values between
`0` and `1`. This is how a set indicator becomes a function with values in `[0, 1]`, for example
a probability of membership. For `0 ≤ y ≤ 1`, the deviation `|𝟙_s x - y|` of such an indicator
from `y` is `1 - y` on `s` and `y` off `s`.

## Main results

* `Set.indicator_one_nonneg`: `0 ≤ s.indicator 1 a`.
* `Set.indicator_one_le_one`: `s.indicator 1 a ≤ 1`.
* `Set.abs_indicator_one_sub_of_mem_Icc`: `|s.indicator 1 x - y| = if x ∈ s then 1 - y else y`
  for `y ∈ [0, 1]`.
-/

public section

namespace Set

section ZeroLEOne

variable {α M : Type*} [Zero M] [One M] [Preorder M] [ZeroLEOneClass M]

/-- The indicator of a set with value one is nonnegative. -/
theorem indicator_one_nonneg (s : Set α) (a : α) : 0 ≤ s.indicator (1 : α → M) a :=
  indicator_nonneg (fun _ _ => zero_le_one) a

/-- The indicator of a set with value one is at most one. -/
theorem indicator_one_le_one (s : Set α) (a : α) : s.indicator (1 : α → M) a ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) a

end ZeroLEOne

section AbsSub

variable {α R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [One R]

/-- For `0 ≤ y ≤ 1`, `|𝟙_s x - y|` is `1 - y` on `s` and `y` off `s`. -/
theorem abs_indicator_one_sub_of_mem_Icc (s : Set α) (x : α) [Decidable (x ∈ s)] {y : R}
    (hy : y ∈ Icc 0 1) :
    |s.indicator 1 x - y| = if x ∈ s then 1 - y else y := by
  by_cases hx : x ∈ s
  · simp [hx, abs_of_nonneg (sub_nonneg.2 hy.2)]
  · simp [hx, abs_of_nonneg hy.1]

end AbsSub

end Set
