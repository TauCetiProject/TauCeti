/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.Basic
public import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Probability.Exchangeability.Stationary

/-!
# Limiting frequencies of stationary and exchangeable sequences

For a stationary sequence `X` and a measurable set `s`, the frequency `#{i < n | X i ∈ s} / n` of
the visits to `s` converges almost surely, by Birkhoff's pointwise ergodic theorem on path space.
Exchangeable sequences are stationary, so the same holds for them. No condition on the state space
is needed.

The limit is written as the upper limit of the frequencies, which is a function of the path. For
the identification of the limit with the mass that a directing measure gives to `s`, see
`TauCeti.Probability.ConditionallyIIDWith.tendsto_card_filter_div_ae`.

## Main results

* `MeasureTheory.MeasurePreserving.ae_tendsto_card_filter_mem_div`: the frequency of the visits of
  a stationary sequence to a measurable set converges almost surely to its upper limit.
* `TauCeti.Probability.Exchangeable.ae_tendsto_card_filter_mem_div`: the same for an exchangeable
  sequence.

## References

* O. Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Springer, 2005, §1.1.
-/

public section

open MeasureTheory Filter Topology Finset TauCeti.Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : ℕ → Ω → α} {s : Set α} [DecidablePred (· ∈ s)]

/-- **The visit frequencies of a stationary sequence converge.** If the shift preserves the path
law of `X` and `s` is measurable, then the frequency `#{i < n | X i ∈ s} / n` converges almost
surely. The limit is written as the upper limit of the frequencies. -/
theorem MeasureTheory.MeasurePreserving.ae_tendsto_card_filter_mem_div
    (h : MeasurePreserving (shift α) (pathLaw μ X) (pathLaw μ X))
    (hX : ∀ i, AEMeasurable (X i) μ) (hs : MeasurableSet s) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (#{i ∈ range n | X i ω ∈ s} : ℝ) / n) atTop
      (𝓝 (limsup (fun n : ℕ => (#{i ∈ range n | X i ω ∈ s} : ℝ) / n) atTop)) := by
  have : IsFiniteMeasure (pathLaw μ X) := by rw [pathLaw_def]; infer_instance
  have hint : Integrable (fun x : ℕ → α => s.indicator (1 : α → ℝ) (x 0)) (pathLaw μ X) :=
    (integrable_const (1 : ℝ)).indicator (measurable_pi_apply 0 hs)
  have hlim := h.ae_tendsto_birkhoffAverage_condExp hint
  rw [pathLaw_def] at hlim
  filter_upwards [ae_of_ae_map (AEMeasurable.of_eval hX) hlim] with ω hω
  -- The frequencies are the Birkhoff averages of the indicator of `{x | x 0 ∈ s}`.
  have hfreq := hω.congr (f₂ := fun n : ℕ => (#{i ∈ range n | X i ω ∈ s} : ℝ) / n) fun n => by
    rw [birkhoffAverage_shift_comp_eval]
    simp [Set.indicator_apply, div_eq_inv_mul]
  rwa [hfreq.limsup_eq]

/-- **The visit frequencies of an exchangeable sequence converge.** For an exchangeable sequence
`X` and a measurable set `s`, the frequency `#{i < n | X i ∈ s} / n` converges almost surely. The
limit is written as the upper limit of the frequencies. -/
theorem TauCeti.Probability.Exchangeable.ae_tendsto_card_filter_mem_div (h : Exchangeable μ X)
    (hX : ∀ i, AEMeasurable (X i) μ) (hs : MeasurableSet s) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (#{i ∈ range n | X i ω ∈ s} : ℝ) / n) atTop
      (𝓝 (limsup (fun n : ℕ => (#{i ∈ range n | X i ω ∈ s} : ℝ) / n) atTop)) :=
  (h.measurePreserving_shift hX).ae_tendsto_card_filter_mem_div hX hs
