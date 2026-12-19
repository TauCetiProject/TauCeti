/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.Field.Basic

/-!
# `ENNReal.ofReal` of a positive part

`ENNReal.ofReal` truncates at `0`, so it does not see the positive part of a real number, even
after division by a nonnegative constant (`ENNReal.ofReal_posPart_div`). This identifies the
density of the positive part of a signed density with that of the density itself.
-/

public section

namespace ENNReal

/-- `ENNReal.ofReal` truncates at `0`, so it takes the same value at `x⁺ / c` and at `x / c` for
`c ≥ 0`. -/
theorem ofReal_posPart_div {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ENNReal.ofReal (x⁺ / c) = ENNReal.ofReal (x / c) := by
  rw [posPart_def, ← max_div_div_right hc, ENNReal.ofReal_max, zero_div, ENNReal.ofReal_zero,
    max_eq_left zero_le]

end ENNReal
