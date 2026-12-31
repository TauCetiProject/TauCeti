/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order

/-!
# Centred bounded functions

For a function `w` with values in `[0, a]` and a sub-σ-algebra `m`, the conditional expectation
`E[w | m]` also takes values in `[0, a]`, so the centred term `w - E[w | m]` has square at most
`a (w + E[w | m])`. Integrating over an event `B` of `m`, where `w` and `E[w | m]` have the same
integral, bounds the second moment of the centred term on `B` by `2 a ∫_B E[w | m]`.

Let `w` be integrable, and let the measure be σ-finite on `m`. If the values of `w` lie almost
everywhere in an interval whose ends are known conditionally, then the centred term is almost
everywhere at most the width of the interval in absolute value.

## Main results

* `TauCeti.MeasureTheory.integral_sq_indicator_sub_condExp_le`: for `w` with values in `[0, a]`
  and `B` measurable for `m`, `∫_B (w - E[w | m])² ≤ 2 a ∫_B E[w | m]`.
* `MeasureTheory.Integrable.abs_sub_condExp_le`: for integrable `w` with values in `[A, B]`,
  where `A` and `B` are almost everywhere strongly `m`-measurable and the measure is σ-finite on
  `m`, `|w - E[w | m]| ≤ B - A` almost everywhere.
-/

public section

open MeasureTheory

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} {a : ℝ}

/-- On an event `B`, the centred term `w - q` of two functions with values in `[0, a]` has
square at most `a (w + q)`. -/
private lemma sq_indicator_sub_le {B : Set Ω} {w q : Ω → ℝ} {ω : Ω} (hw : w ω ∈ Set.Icc 0 a)
    (hq : q ω ∈ Set.Icc 0 a) :
    B.indicator (w - q) ω ^ 2 ≤ a * (B.indicator w ω + B.indicator q ω) := by
  by_cases hω : ω ∈ B
  · simp only [Set.indicator_of_mem hω, Pi.sub_apply]
    nlinarith [hw.1, hw.2, hq.1, hq.2]
  · simp [Set.indicator_of_notMem hω]

/-- On an event `B` of a sub-σ-algebra `m`, the centred term `w - E[w | m]` of a function `w` with
values in `[0, a]` has second moment at most `2 a ∫_B E[w | m]`. -/
theorem integral_sq_indicator_sub_condExp_le [IsFiniteMeasure μ] (hm : m ≤ m₀) {w : Ω → ℝ}
    {B : Set Ω} (hB : MeasurableSet[m] B) (hw : AEStronglyMeasurable w μ)
    (hwa : ∀ᵐ ω ∂μ, w ω ∈ Set.Icc 0 a) :
    ∫ ω, B.indicator (w - μ[w | m]) ω ^ 2 ∂μ ≤ 2 * a * ∫ ω, B.indicator (μ[w | m]) ω ∂μ := by
  have hBm : MeasurableSet B := hm _ hB
  have hwi : Integrable w μ := Integrable.of_mem_Icc 0 a hw.aemeasurable hwa
  have hw2 : MemLp w 2 μ := memLp_of_bounded hwa hw 2
  have hqa := (convex_Icc 0 a).condExp_mem hm hwi isClosed_Icc hwa
  have hBw : ∫ ω, B.indicator w ω ∂μ = ∫ ω, B.indicator (μ[w | m]) ω ∂μ := by
    rw [integral_indicator hBm, integral_indicator hBm, setIntegral_condExp hm hwi hB]
  calc ∫ ω, B.indicator (w - μ[w | m]) ω ^ 2 ∂μ
      ≤ ∫ ω, a * (B.indicator w ω + B.indicator (μ[w | m]) ω) ∂μ := by
        refine integral_mono_ae
          (((hw2.sub (hw2.condExp one_le_two)).indicator
            hBm.nullMeasurableSet).integrable_sq)
          (((hwi.indicator hBm).add (integrable_condExp.indicator hBm)).const_mul a) ?_
        filter_upwards [hwa, hqa] with ω hw hq
        exact sq_indicator_sub_le hw hq
    _ = 2 * a * ∫ ω, B.indicator (μ[w | m]) ω ∂μ := by
        rw [integral_const_mul, integral_add (hwi.indicator hBm)
          (integrable_condExp.indicator hBm), hBw]
        ring

/-- Let `m` be a sub-σ-algebra on which `μ` is σ-finite. If an integrable function `X` takes values
in `[A, B]`, where `A` and `B` are almost everywhere strongly `m`-measurable, then
`|X - E[X | m]| ≤ B - A` almost everywhere. -/
theorem _root_.MeasureTheory.Integrable.abs_sub_condExp_le {X A B : Ω → ℝ} (hX : Integrable X μ)
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (hA : AEStronglyMeasurable[m] A μ)
    (hB : AEStronglyMeasurable[m] B μ) (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (B ω)) :
    ∀ᵐ ω ∂μ, |X ω - μ[X | m] ω| ≤ B ω - A ω := by
  filter_upwards [hbound, hX.condExp_mem_Icc hm hA hB hbound] with ω h h'
  simpa only [Real.dist_eq] using Real.dist_le_of_mem_Icc h h'

end MeasureTheory

end TauCeti
