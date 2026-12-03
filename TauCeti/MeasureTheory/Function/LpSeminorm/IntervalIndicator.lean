/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# `Lᵖ` functions on short intervals

A function `f ∈ Lᵖ(μ)` with `1 ≤ p < ∞` has uniformly small `Lᵖ` seminorm on sets of small
measure (`MeasureTheory.MemLp.eLpNorm_indicator_le`). For a measure `μ ≤ volume` on `ℝ`, such as
Lebesgue measure restricted to an interval, this file records the form of this fact used for
equations in time: the seminorm of `f` on every interval of length at most some `δ > 0` is at most
`ε` (`MeasureTheory.MemLp.exists_pos_eLpNorm_indicator_le_of_subset_Icc`).
-/

public section

namespace MeasureTheory.MemLp

open Set
open scoped ENNReal

/-- **`Lᵖ` functions are small on short intervals.** Let `μ ≤ volume` be a measure on `ℝ` and
`f ∈ Lᵖ(μ)` with `1 ≤ p < ∞`. For every `ε > 0` there is `δ > 0` such that `‖1_s f‖_{Lᵖ(μ)} ≤ ε`
for every measurable subset `s` of an interval `[a, b]` with `b - a ≤ δ`. -/
theorem exists_pos_eLpNorm_indicator_le_of_subset_Icc {F : Type*} [NormedAddCommGroup F]
    {μ : Measure ℝ} (hμ : μ ≤ volume) {f : ℝ → F} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃s : Set ℝ⦄ ⦃a b : ℝ⦄, MeasurableSet s → s ⊆ Icc a b → b - a ≤ δ →
      eLpNorm (s.indicator f) p μ ≤ ε := by
  obtain ⟨δ₀, hδ₀, hsmall⟩ := hf.eLpNorm_indicator_le hp hp' hε
  obtain ⟨δ, hδ, hδδ₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ₀
  refine ⟨δ, NNReal.coe_pos.2 (ENNReal.coe_pos.1 hδ), fun s a b hs hsab hab ↦
    hsmall s hs.nullMeasurableSet ((hμ s).trans ((measure_mono hsab).trans ?_))⟩
  rw [Real.volume_Icc]
  exact (ENNReal.ofReal_le_ofReal hab).trans (ENNReal.ofReal_coe_nnreal.trans_le hδδ₀.le)

end MeasureTheory.MemLp
