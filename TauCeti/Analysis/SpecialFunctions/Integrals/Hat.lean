/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Hat
import TauCeti.Analysis.Spline.BSpline.Centered
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integral of the hat function

The hat function `TauCeti.hatFunction`, which vanishes outside `[-1, 1]`, has integral `1` over
every interval `[a, b]` with `a ≤ -1` and `1 ≤ b` (`TauCeti.integral_hatFunction`).
-/

public section

open Set

namespace TauCeti

/-- The hat function has integral `1` over every interval that contains its support `[-1, 1]`. -/
theorem integral_hatFunction {a b : ℝ} (ha : a ≤ -1) (hb : 1 ≤ b) :
    ∫ t in a..b, hatFunction t = 1 := by
  -- the hat function is the centred B-spline of order two
  have hhat : hatFunction = centeredBSpline 1 := funext fun t ↦ by
    rw [hatFunction_def, centeredBSpline_one_apply, max_comm]
  have hsupp : Function.support (centeredBSpline 1) ⊆ Icc a b :=
    (support_centeredBSpline_subset 1).trans <|
      Icc_subset_Icc (by norm_num [ha]) (by norm_num [hb])
  rw [hhat, intervalIntegral.integral_eq_integral_of_support_subset_Icc hsupp,
    integral_centeredBSpline]

end TauCeti
