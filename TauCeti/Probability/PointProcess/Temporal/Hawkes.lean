/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Temporal.Basic

/-!
# The linear Hawkes intensity

The linear Hawkes intensity with background rate `ν` and excitation kernel `h` of a temporal point
measure `ω` is `λ(t) = ν + ∫_{[0, t) × E} h(t - s) ω(ds, dz)`: every event at a time `s < t` adds
`h(t - s)` to the intensity at time `t`, and an event at time `t` itself does not count. The
integrated intensity has the closed form
`∫₀ᵀ λ(t) dt = ν T + ∫_{(0, T] × E} H(T - s) ω(ds, dz)` with `H(r) = ∫₀ʳ h`.
This is an identity for every `ω`; the file does not construct a Hawkes process.

## Main definitions

* `TauCeti.temporalHawkesIntensity ν h ω t`: the linear Hawkes intensity, with values in `[0, ∞]`.

## Main results

* `TauCeti.temporalHawkesIntensity_of_measure_eq_zero`: without events before time `t`, the
  intensity at `t` is `ν`.
* `TauCeti.measurable_temporalHawkesIntensity`: for a measurable kernel, the intensity is
  measurable in time.
* `TauCeti.lintegral_temporalHawkesIntensity`: the closed form of the integrated intensity.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. I,
  2nd ed., Springer, 2003, Example 7.2(b), (7.2.6), p. 234.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E]

/-- The **linear Hawkes intensity** `ν + ∫_{[0, t) × E} h(t - s) ω(ds, dz)` at time `t` of a
temporal point measure `ω`, with background rate `ν` and excitation kernel `h`. -/
def temporalHawkesIntensity (ν : ℝ≥0) (h : ℝ≥0 → ℝ≥0) (ω : TemporalPointMeasure E) (t : ℝ≥0) :
    ℝ≥0∞ :=
  ν + ∫⁻ q in Iio t ×ˢ univ, (h (t - q.1) : ℝ≥0∞) ∂(ω : Measure (ℝ≥0 × E))

theorem temporalHawkesIntensity_def (ν : ℝ≥0) (h : ℝ≥0 → ℝ≥0) (ω : TemporalPointMeasure E)
    (t : ℝ≥0) : temporalHawkesIntensity ν h ω t =
      ν + ∫⁻ q in Iio t ×ˢ univ, (h (t - q.1) : ℝ≥0∞) ∂(ω : Measure (ℝ≥0 × E)) :=
  (rfl)

/-- If there is no event before time `t`, then the Hawkes intensity at time `t` is the background
rate. -/
theorem temporalHawkesIntensity_of_measure_eq_zero (ν : ℝ≥0) (h : ℝ≥0 → ℝ≥0)
    {ω : TemporalPointMeasure E} {t : ℝ≥0}
    (hω : (ω : Measure (ℝ≥0 × E)) (Iio t ×ˢ univ) = 0) : temporalHawkesIntensity ν h ω t = ν := by
  rw [temporalHawkesIntensity_def, setLIntegral_measure_zero _ _ hω, add_zero]

/-- At time `0` the Hawkes intensity is the background rate. -/
@[simp]
theorem temporalHawkesIntensity_zero_right (ν : ℝ≥0) (h : ℝ≥0 → ℝ≥0)
    (ω : TemporalPointMeasure E) : temporalHawkesIntensity ν h ω 0 = ν :=
  temporalHawkesIntensity_of_measure_eq_zero ν h (by simp)

/-- With the zero kernel the Hawkes intensity is the background rate. -/
@[simp]
theorem temporalHawkesIntensity_zero_kernel (ν : ℝ≥0) (ω : TemporalPointMeasure E) (t : ℝ≥0) :
    temporalHawkesIntensity ν 0 ω t = ν := by
  simp [temporalHawkesIntensity_def]

/-- The contribution `h(t - s)` of an event at time `s < t` to the Hawkes intensity at time `t`,
extended by `0` to `s ≥ t`, is jointly measurable. -/
private theorem measurable_hawkesContribution {h : ℝ≥0 → ℝ≥0} (hm : Measurable h) :
    Measurable fun p : ℝ≥0 × ℝ≥0 × E ↦
      (Ioi p.2.1).indicator (fun t ↦ (h (t - p.2.1) : ℝ≥0∞)) p.1 := by
  have hs : MeasurableSet {p : ℝ≥0 × ℝ≥0 × E | p.2.1 < p.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact (show Measurable fun p : ℝ≥0 × ℝ≥0 × E ↦ (h (p.1 - p.2.1) : ℝ≥0∞) by fun_prop).indicator hs

/-- The Hawkes intensity as an integral over all events. -/
private theorem temporalHawkesIntensity_eq_add_lintegral (ν : ℝ≥0) (h : ℝ≥0 → ℝ≥0)
    (ω : TemporalPointMeasure E) (t : ℝ≥0) : temporalHawkesIntensity ν h ω t =
      ν + ∫⁻ q, (Ioi q.1).indicator (fun t ↦ (h (t - q.1) : ℝ≥0∞)) t ∂(ω : Measure (ℝ≥0 × E)) := by
  rw [temporalHawkesIntensity_def, ← lintegral_indicator (measurableSet_Iio.prod .univ)]
  congr 2 with q
  simp [indicator_apply]

/-- For a measurable kernel, the Hawkes intensity of a temporal point measure is a measurable
function of time. -/
theorem measurable_temporalHawkesIntensity (ν : ℝ≥0) {h : ℝ≥0 → ℝ≥0} (hm : Measurable h)
    (ω : TemporalPointMeasure E) : Measurable (temporalHawkesIntensity ν h ω) := by
  simp only [funext (temporalHawkesIntensity_eq_add_lintegral ν h ω)]
  exact measurable_const.add (measurable_hawkesContribution hm).lintegral_prod_right'

/-- **The integrated Hawkes intensity in closed form**:
`∫₀ᵀ λ(t) dt = ν T + ∫_{(0, T] × E} H(T - s) ω(ds, dz)` with `H(r) = ∫₀ʳ h`, for a measurable
kernel `h` and every temporal point measure `ω`. Both sides may be infinite. -/
theorem lintegral_temporalHawkesIntensity (ν : ℝ≥0) {h : ℝ≥0 → ℝ≥0} (hm : Measurable h)
    (ω : TemporalPointMeasure E) (T : ℝ≥0) :
    ∫⁻ t in Ioc 0 T, temporalHawkesIntensity ν h ω t ∂nnvolume =
      ν * T + ∫⁻ q in Ioc 0 T ×ˢ univ,
        ∫⁻ s in Ioc 0 (T - q.1), (h s : ℝ≥0∞) ∂nnvolume ∂(ω : Measure (ℝ≥0 × E)) := by
  simp only [temporalHawkesIntensity_eq_add_lintegral]
  rw [lintegral_add_left measurable_const, setLIntegral_const, nnvolume_Ioc, tsub_zero,
    lintegral_lintegral_swap (measurable_hawkesContribution hm).aemeasurable,
    ← lintegral_indicator (measurableSet_Ioc.prod .univ)]
  congr 1
  have h0 : ∀ᵐ q ∂(ω : Measure (ℝ≥0 × E)), q.1 ≠ 0 :=
    measure_mono_null (fun q hq ↦ by simpa using hq) ω.measure_zero_prod_univ
  refine lintegral_congr_ae (h0.mono fun q hq ↦ ?_)
  -- an event at time `s` contributes `∫ h (t - s) dt` over `(s, T]`
  have hinter : Ioi q.1 ∩ Ioc 0 T = Ioc q.1 T := by
    ext t
    exact ⟨fun ht ↦ ⟨ht.1, ht.2.2⟩, fun ht ↦ ⟨ht.1, zero_le.trans_lt ht.1, ht.2⟩⟩
  simp only [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hinter, setLIntegral_Ioc_comp_sub_right_nnvolume (fun s ↦ (h s : ℝ≥0∞))]
  by_cases hT : q.1 ≤ T
  · rw [indicator_of_mem (by simp [hT, pos_iff_ne_zero, hq])]
  · rw [indicator_of_notMem (by simp [hT]), tsub_eq_zero_of_le (not_le.1 hT).le]
    simp

end TauCeti
