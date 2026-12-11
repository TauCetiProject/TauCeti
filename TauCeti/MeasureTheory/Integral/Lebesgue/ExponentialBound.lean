/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# An exponential integral bound from a set and its complement

For a nonpositive function `f` equal to a constant `z` outside a set `G`, the exponential
moment is bounded by the outer measure of `G` plus `exp (z / ε)` times the total mass.
No measurability of `f` or `G` and no finiteness of the measure are required.

## Main results

* `MeasureTheory.Measure.lintegral_ofReal_exp_div_le_measure_add`: the exponential moment bound.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*}

/-- The exponential moment of a nonpositive function `f` that equals `z` off a set `G` is at most
`μ G + exp (z / ε) * μ univ`. -/
theorem lintegral_ofReal_exp_div_le_measure_add [MeasurableSpace X] (μ : Measure X)
    (ε : ℝ≥0) {G : Set X} {f : X → ℝ} {z : ℝ} (hf : ∀ y, f y ≤ 0) (hfG : ∀ y ∉ G, f y = z) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε)) ∂μ ≤
      μ G + ENNReal.ofReal (Real.exp (z / ε)) * μ Set.univ := by
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε)) ∂μ
      ≤ ∫⁻ y, (G.indicator 1 y + ENNReal.ofReal (Real.exp (z / ε))) ∂μ :=
        lintegral_mono fun y => ?_
    _ = ∫⁻ y, G.indicator 1 y ∂μ + ENNReal.ofReal (Real.exp (z / ε)) * μ Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ _ := by gcongr; exact lintegral_indicator_one_le G
  by_cases hy : y ∈ G
  · refine le_add_right ?_
    rw [Set.indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (hf y) ε.coe_nonneg))
  · rw [hfG y hy]
    exact le_add_self

end MeasureTheory.Measure
