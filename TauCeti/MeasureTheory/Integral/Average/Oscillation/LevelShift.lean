/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Integral.Average

/-!
# Superlevel sets of the deviation from a constant and from the average

Let `f` be a.e. strongly measurable on a set `s` with `0 < μ s < ∞`, with values in a complete
normed space. Its average `f_s` is within `β` of any constant `c₀` whose mean deviation from `f` on
`s` is at most `β`. So the points of `s` where `f` deviates from `c₀` by more than `α + β` are among
those where it deviates from `f_s` by more than `α`. The inequality between the measures of these
sets also holds when `μ s = 0`, because both sides are zero. In the John–Nirenberg inequality it
passes from the average over a ball to the average over a smaller one, at the cost of shifting the
level by `β`.

## Main results

* `TauCeti.measure_inter_le_measure_setOf_lt_enorm_sub_setAverage`: for a complete normed space
  `F`, a finite-measure set `s`, an a.e. strongly measurable `f` on `s` with mean deviation
  `⨍⁻ z in s, ‖f z - c₀‖ₑ ∂μ ≤ β`, and `E'` whose intersection `E' ∩ s` lies in the strict
  superlevel set `{z | α + β < ‖f z - c₀‖ₑ}`, we have
  `μ (E' ∩ s) ≤ μ {z ∈ s | α < ‖f z - f_s‖ₑ}`.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X}

/-- Level-shift measure comparison on an arbitrary finite-measure set `s`: for a complete normed
space `F`, an a.e. strongly measurable `f` on `s` with `⨍⁻ z in s, ‖f z - c₀‖ₑ ∂μ ≤ β`, and a
set `E'` whose intersection `E' ∩ s` lies in the strict superlevel set
`{z | α + β < ‖f z - c₀‖ₑ}`, we have
`μ (E' ∩ s) ≤ μ {z ∈ s | α < ‖f z - ⨍ w in s, f w ∂μ‖ₑ}`. -/
theorem measure_inter_le_measure_setOf_lt_enorm_sub_setAverage [CompleteSpace F]
    {s : Set X} (hs : μ s ≠ ∞) {f : X → F} (hf : AEStronglyMeasurable f (μ.restrict s))
    {α β : ℝ≥0∞} {c₀ : F} {E' : Set X} (hE' : ∀ z ∈ E' ∩ s, α + β < ‖f z - c₀‖ₑ)
    (hle : ⨍⁻ z in s, ‖f z - c₀‖ₑ ∂μ ≤ β) :
    μ (E' ∩ s) ≤ μ {z ∈ s | α < ‖f z - ⨍ w in s, f w ∂μ‖ₑ} := by
  rcases eq_or_ne (μ s) 0 with h0 | hpos
  · exact (measure_mono inter_subset_right).trans (by simp [h0])
  have hdrift : ‖(⨍ w in s, f w ∂μ) - c₀‖ₑ ≤ β :=
    (enorm_setAverage_sub_le_setLAverage hf hpos hs c₀).trans hle
  exact measure_mono fun z hz ↦
    ⟨hz.2, lt_of_add_lt_add_right <| (hE' z hz).trans_le <|
      (eNorm_sub_le_eNorm_sub_add_eNorm_sub (f z) (⨍ w in s, f w ∂μ) c₀).trans
        (add_le_add_right hdrift _)⟩

end TauCeti
