/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.LocalTime

/-!
# Examples: the local time at the infimum of a spectrally positive Lévy process

The conclusions of `TauCeti.IsSpectrallyPositive.runningInf_isLocalTime`, with the Stieltjes measure
of minus the running infimum `I` described only by its masses `I s - I t` on `(s, t]` and `0` at
time `0`: some measure with these masses is carried by the times at which the path equals `I`.
-/

public section

open MeasureTheory Set TauCeti.Cadlag
open scoped ENNReal NNReal

namespace TauCeti.Examples.SpectrallyPositive

/-- Minus the running infimum of a spectrally positive Lévy process increases only at zeros of the
reflected process, its Stieltjes measure is carried by these zeros, and its inverse is the
first-passage time below a level. -/
example {Q : Measure (Cadlag ℝ)} (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) :
    ∀ᵐ x ∂Q, (∀ s t, s ≤ t → runningInf x t < runningInf x s →
        ∃ u ∈ Icc s t, reflected x u = 0) ∧
      (∃ μ : Measure ℝ≥0, (∀ s t, s ≤ t →
          μ (Ioc s t) = ENNReal.ofReal (runningInf x s - runningInf x t)) ∧
        μ {0} = 0 ∧ μ {u | reflected x u ≠ 0} = 0) ∧
      ∀ a : ℝ, 0 ≤ a →
        firstPassageBelow a x = ⨅ (t : ℝ≥0) (_ : a < -runningInf x t), (t : ℝ≥0∞) := by
  filter_upwards [hQ.runningInf_isLocalTime] with x ⟨_, hinc, ⟨hIoc, hatom, hzero⟩, hinv⟩
  refine ⟨fun s t _ h ↦ ?_, ⟨runningInfMeasure x, fun s t _ ↦ hIoc s t, hatom 0, hzero⟩,
    fun a _ ↦ hinv a⟩
  obtain ⟨u, hu, hu0⟩ := hinc s t h
  exact ⟨u, Ioc_subset_Icc_self hu, hu0⟩

end TauCeti.Examples.SpectrallyPositive
