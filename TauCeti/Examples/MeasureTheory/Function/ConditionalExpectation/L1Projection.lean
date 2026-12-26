/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection

/-!
# The conditional expectation on `L¹` can lose the integral

The conditional expectation `TauCeti.condExpL1Proj` on `L¹(μ)` exists for every measure and every
sub-σ-algebra, but it need not preserve integrals over sets of infinite measure. For Lebesgue
measure on `ℝ` and the trivial σ-algebra `{∅, ℝ}` its values are integrable constants, and the only
such constant is `0`. So the conditional expectation of the indicator of `[0, 1]` is `0`
(`TauCeti.Examples.condExpL1Proj_bot_indicator_Icc`), although the integral of this indicator over
`ℝ` is `1` (`TauCeti.Examples.integral_indicatorConstLp_Icc`).
-/

public section

open MeasureTheory Set

namespace TauCeti.Examples

/-- For Lebesgue measure on `ℝ` and the trivial σ-algebra, the conditional expectation on `L¹`
sends the indicator of `[0, 1]` to `0`. -/
theorem condExpL1Proj_bot_indicator_Icc :
    condExpL1Proj ℝ bot_le volume
      (indicatorConstLp 1 (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).nullMeasurableSet
        (by simp) 1) = 0 := by
  rw [condExpL1Proj_bot Real.volume_univ, zero_apply]

/-- The integral over `ℝ` of the class of the indicator of `[0, 1]` is `1`. -/
theorem integral_indicatorConstLp_Icc :
    ∫ x, indicatorConstLp 1 (μ := volume)
      (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).nullMeasurableSet
      (by simp) (1 : ℝ) x = 1 := by
  rw [integral_indicatorConstLp]
  simp [Measure.real]

end TauCeti.Examples
