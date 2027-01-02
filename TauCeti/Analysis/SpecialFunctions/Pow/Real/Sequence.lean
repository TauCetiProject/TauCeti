/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers of sequence indices

The eventual equality below absorbs division by the index into the power of that index.
This lets coefficient estimates keep an arbitrary weight, such as a power of the logarithm.
-/

public section

open Filter

namespace Real

/-- Dividing a weighted power sequence by its index eventually lowers the exponent by one,
with no restriction on the weight. -/
theorem rpow_mul_div_eventuallyEq (α : ℝ) (v : ℕ → ℝ) :
    (fun n : ℕ ↦ (n : ℝ) ^ α * v n / n) =ᶠ[atTop] fun n ↦ (n : ℝ) ^ (α - 1) * v n := by
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.rpow_sub_one (by exact_mod_cast hn), mul_div_right_comm]

end Real
