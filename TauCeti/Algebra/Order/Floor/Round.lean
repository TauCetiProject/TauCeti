/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round

/-!
# Rounding to a multiple

In an ordered field with a floor, `round (t / a) * a` is a multiple of `a > 0` nearest to `t`. It is
at distance at most `a / 2` from `t`.

## Main results

* `TauCeti.abs_sub_round_div_mul_le`: `|t - round (t / a) * a| ≤ a / 2` for `0 < a`.
-/

public section

namespace TauCeti

/-- Rounding `t / a` moves `t` by at most `a / 2`: `|t - round (t / a) * a| ≤ a / 2` for `0 < a`. -/
theorem abs_sub_round_div_mul_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] (t : K) {a : K} (ha : 0 < a) : |t - round (t / a) * a| ≤ a / 2 := by
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (t / a)) ha.le
  rwa [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, sub_mul, div_mul_cancel₀ t ha.ne',
    one_div_mul_eq_div] at h

end TauCeti
