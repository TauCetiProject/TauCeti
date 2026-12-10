/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Ring.Int

import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
# Positive and negative parts of exact integer quotients
-/

public section

namespace TauCeti

/-- If integer division is exact, taking the positive part commutes with reconstructing
the dividend from a nonnegative divisor and its quotient. -/
theorem posPart_eq_mul_ediv {x r : ℤ} (hr : 0 ≤ r) (hx : r ∣ x) :
    x⁺ = r * (x / r)⁺ := by
  simp only [posPart_def, mul_max_of_nonneg _ _ hr, mul_zero, Int.mul_ediv_cancel' hx]

/-- If integer division is exact, taking the negative part commutes with reconstructing
the dividend from a nonnegative divisor and its quotient. -/
theorem negPart_eq_mul_ediv {x r : ℤ} (hr : 0 ≤ r) (hx : r ∣ x) :
    x⁻ = r * (x / r)⁻ := by
  simpa only [posPart_neg, Int.neg_ediv_of_dvd hx] using posPart_eq_mul_ediv hr hx.neg_right

end TauCeti
