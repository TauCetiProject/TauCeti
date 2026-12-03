/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations

/-!
# Symmetric truncated differences in `ℝ≥0∞`

For `x y : ℝ≥0∞` the sum `x - y + (y - x)` of the two truncated differences is the extended
distance between `x` and `y`: one of the two summands vanishes. For finite `x` and `y` it is read
in `ℝ` as `|x.toReal - y.toReal|` (`ENNReal.toReal_sub_add_sub_eq_abs`). This lets an `ℓ¹`
distance between families of finite masses be computed in `ℝ≥0∞`, where infinite sums of
nonnegative terms need no summability hypotheses, and read off in `ℝ` at the end.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- For finite `x` and `y`, the sum of the two truncated differences `x - y` and `y - x` is
`|x.toReal - y.toReal|` in `ℝ`. -/
theorem toReal_sub_add_sub_eq_abs {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    (x - y + (y - x)).toReal = |x.toReal - y.toReal| := by
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, toReal_sub_of_le h hy, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (toReal_mono hy h))]
  · rw [tsub_eq_zero_of_le h, add_zero, toReal_sub_of_le h hx,
      abs_of_nonneg (sub_nonneg.2 (toReal_mono hx h))]

end ENNReal
