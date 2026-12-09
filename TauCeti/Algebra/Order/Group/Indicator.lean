/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Algebra.Order.ZeroLEOne

/-!
# Bounds on the indicator of a set with value one

In an ordered type with `0 ≤ 1`, the indicator `s.indicator 1` of a set `s` takes values between
`0` and `1`. This is how a set indicator becomes a function with values in `[0, 1]`, for example
a probability of membership.

## Main results

* `Set.indicator_one_nonneg`: `0 ≤ s.indicator 1 a`.
* `Set.indicator_one_le_one`: `s.indicator 1 a ≤ 1`.
-/

public section

namespace Set

variable {α M : Type*} [Zero M] [One M] [Preorder M] [ZeroLEOneClass M]

/-- The indicator of a set with value one is nonnegative. -/
theorem indicator_one_nonneg (s : Set α) (a : α) : 0 ≤ s.indicator (1 : α → M) a :=
  indicator_nonneg (fun _ _ => zero_le_one) a

/-- The indicator of a set with value one is at most one. -/
theorem indicator_one_le_one (s : Set α) (a : α) : s.indicator (1 : α → M) a ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) a

end Set
