/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Hat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integral of the hat function

The hat function `TauCeti.hatFunction`, which vanishes outside `[-1, 1]`, has integral `1` over
every interval `[a, b]` with `a ≤ -1` and `1 ≤ b` (`TauCeti.integral_hatFunction`).
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The hat function has integral `1` over every interval that contains its support `[-1, 1]`. -/
theorem integral_hatFunction {a b : ℝ} (ha : a ≤ -1) (hb : 1 ≤ b) :
    ∫ t in a..b, hatFunction t = 1 := by
  have hint (a b : ℝ) : IntervalIntegrable hatFunction volume a b :=
    continuous_hatFunction.intervalIntegrable a b
  -- the integral over `[0, b]`; the one over `[a, 0]` follows by symmetry
  have hright {b : ℝ} (hb : 1 ≤ b) : ∫ t in (0 : ℝ)..b, hatFunction t = 1 / 2 := by
    have h₁ : ∫ t in (0 : ℝ)..1, hatFunction t = 1 / 2 := calc
      _ = ∫ t in (0 : ℝ)..1, (1 - t) := intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        exact hatFunction_of_mem_Icc ht.1 ht.2
      _ = 1 / 2 := by simp [intervalIntegral.integral_comp_sub_left fun t : ℝ ↦ t]
    have h₂ : ∫ t in (1 : ℝ)..b, hatFunction t = 0 :=
      intervalIntegral.integral_zero_ae <| .of_forall fun t ht ↦ by
        rw [uIoc_of_le hb] at ht
        exact hatFunction_eq_zero_iff.2 (ht.1.le.trans (le_abs_self t))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 b), h₁, h₂, add_zero]
  have hleft : ∫ t in a..0, hatFunction t = 1 / 2 := by
    simpa [hright (le_neg_of_le_neg ha)] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := -a) hatFunction).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a 0) (hint 0 b), hleft, hright hb]
  norm_num

end TauCeti
