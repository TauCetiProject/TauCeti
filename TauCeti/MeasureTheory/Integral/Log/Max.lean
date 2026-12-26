/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of truncated logarithms

If `f` is positive almost everywhere and `log f` is integrable, then truncating `f` below at
`ρ > 0` changes the integral of its logarithm by an amount tending to `0` as `ρ ↓ 0`:
`∫ log (max (f y) ρ) dμ(y) → ∫ log (f y) dμ(y)`. For the logarithmic kernel `f y = |x - y|` of
a measure on `ℝ` this is the truncation of the kernel at a non-atomic point `x`.

## Main results

* `MeasureTheory.Measure.tendsto_integral_log_max`: the integral of the truncated logarithm
  converges to the integral of the logarithm.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.Measure

/-- **Truncated logarithms.** If `f` is positive almost everywhere and `log f` is integrable,
truncating `f` below at `ρ` changes the integral of its logarithm by an amount tending to `0`:
`∫ log (max (f y) ρ) dμ(y) → ∫ log (f y) dμ(y)` as `ρ ↓ 0`. For `0 < ρ ≤ 1` the truncated
logarithm is dominated by `|log f|`. For the logarithmic kernel `f y = |x - y|` this is the
truncation of the kernel at a non-atomic point `x`. -/
theorem tendsto_integral_log_max {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : ∀ᵐ y ∂μ, 0 < f y) (hint : Integrable (fun y ↦ Real.log (f y)) μ) :
    Tendsto (fun ρ : ℝ ↦ ∫ y, Real.log (max (f y) ρ) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, Real.log (f y) ∂μ)) := by
  -- Almost everywhere `f = exp (log f)`, so `f` is a.e. measurable.
  have hfm : AEMeasurable f μ := (Real.measurable_exp.comp_aemeasurable hint.aemeasurable).congr
    (hf.mono fun y hy ↦ Real.exp_log hy)
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |Real.log (f y)|)
    (.of_forall fun ρ ↦ (Real.measurable_log.comp_aemeasurable
      (hfm.max aemeasurable_const)).aestronglyMeasurable) ?_ hint.abs ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
    filter_upwards [hf] with y hpos
    rw [Real.norm_eq_abs]
    rcases le_total ρ (f y) with h | h
    · exact (congrArg (fun r ↦ |Real.log r|) (max_eq_left h)).le
    · have h1 : Real.log (f y) ≤ Real.log ρ := Real.log_le_log hpos h
      have h2 : Real.log ρ ≤ 0 := Real.log_nonpos hρ.1.le hρ.2
      rw [max_eq_right h, abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
  · filter_upwards [hf] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with ρ hρ
    rw [max_eq_left hρ.2.le]

end MeasureTheory.Measure
