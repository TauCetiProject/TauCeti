/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Covering

/-!
# The largest radius of a ball centred near the origin in a union of balls

Read a configuration `μ : Measure (E × ℝ)` as a family of open balls `ball c ρ`. A ball which is
centred in `ball 0 (ρ / 2)` contains `ball 0 (ρ / 2)`, so that ball lies in the cluster of the
origin. This file studies the supremum `A` of the radii of these balls. It bounds the cluster of
the origin from below, by `ball 0 (A / 2) ⊆ μ.originCluster` and `A ≤ μ.clusterDiam`, and in a
Poisson Boolean model its law is explicit. The ball `ball 0 (A / 2)` need not be the largest one
about the origin in the cluster, since several balls together can cover a larger one.

## Main definitions

* `MeasureTheory.Measure.centralBallRadius`: the supremum `A` of the radii `ρ` of the balls of a
  configuration which are centred in `ball 0 (ρ / 2)`.

## Main results

* `MeasureTheory.Measure.ofReal_lt_centralBallRadius_iff`: for a real number `a`, `A > max a 0`
  exactly when the balls of radius `ρ > a` centred in `ball 0 (ρ / 2)` have positive mass.
* `MeasureTheory.Measure.measurable_centralBallRadius`,
  `MeasureTheory.Measure.centralBallRadius_mono`: the radius is measurable and increases when the
  configuration grows.
* `MeasureTheory.Measure.eball_centralBallRadius_subset_originCluster`,
  `MeasureTheory.Measure.centralBallRadius_le_clusterDiam`: the ball of radius `A / 2` about the
  origin lies in its cluster, whose diameter is at least `A`.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_setOf_ofReal_lt_centralBallRadius`: in a
  Poisson Boolean model, for a real number `a`, the event `A > max a 0` has probability
  `1 - expNeg (γ ∫_{(a, ∞)} m (ball 0 (ρ / 2)) ν(dρ))`.

## References

* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: the proof of Lemma 10, for the radius `A` and its law.
-/

public section

open MeasureTheory Measure Metric Module Set TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

section CentralBallRadius

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- The supremum `A` of the radii `ρ` of the balls of the configuration `μ` which are centred in
`ball 0 (ρ / 2)`, up to balls of mass `0`; it is `0` when there is none. -/
noncomputable def centralBallRadius (μ : Measure (E × ℝ)) : ℝ≥0∞ :=
  essSup ({p : E × ℝ | ‖p.1‖ < p.2 / 2}.indicator fun p ↦ ENNReal.ofReal p.2) μ

theorem centralBallRadius_def (μ : Measure (E × ℝ)) :
    μ.centralBallRadius =
      essSup ({p : E × ℝ | ‖p.1‖ < p.2 / 2}.indicator fun p ↦ ENNReal.ofReal p.2) μ :=
  (rfl)

@[simp]
theorem centralBallRadius_zero : (0 : Measure (E × ℝ)).centralBallRadius = 0 :=
  essSup_measure_zero

variable {μ : Measure (E × ℝ)}

/-- For every real `a`, the radius `A` exceeds `max a 0` exactly when the balls of radius `ρ > a`
centred in `ball 0 (ρ / 2)` have positive mass. For `a ≥ 0` the left side says `A > a`. For `a < 0`
it says `A > 0`, and the balls are all those of positive radius centred in `ball 0 (ρ / 2)`. -/
theorem ofReal_lt_centralBallRadius_iff {a : ℝ} :
    ENNReal.ofReal a < μ.centralBallRadius ↔ μ {p | a < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0 := by
  have hset : {p : E × ℝ | a < p.2 ∧ ‖p.1‖ < p.2 / 2} = {p | ENNReal.ofReal a <
      {p : E × ℝ | ‖p.1‖ < p.2 / 2}.indicator (fun p ↦ ENNReal.ofReal p.2) p} := by
    ext p
    by_cases hp : ‖p.1‖ < p.2 / 2
    · have h0 : 0 < p.2 := by linarith [norm_nonneg p.1]
      simp [hp, h0]
    · simp [hp]
  rw [hset, centralBallRadius_def]
  constructor
  · refine fun h h0 ↦ h.not_ge (essSup_le_of_ae_le _ ?_)
    simpa only [Filter.EventuallyLE, ae_iff, not_le] using h0
  · intro h
    by_contra! hle
    exact h (measure_mono_null (ofPred_subset_ofPred.2 fun p hp ↦ hle.trans_lt hp) meas_essSup_lt)

/-- The radius `A` grows when the configuration grows. -/
@[gcongr]
theorem centralBallRadius_mono {ν : Measure (E × ℝ)} (h : μ ≤ ν) :
    μ.centralBallRadius ≤ ν.centralBallRadius :=
  essSup_mono_measure' h

/-- The radius `A` is a measurable function of the configuration. -/
@[fun_prop]
theorem measurable_centralBallRadius [OpensMeasurableSpace E] :
    Measurable (centralBallRadius : Measure (E × ℝ) → ℝ≥0∞) := by
  refine measurable_of_Ioi fun t ↦ ?_
  rcases eq_or_ne t ∞ with rfl | ht
  · simp
  lift t to ℝ≥0 using ht with a ha
  have hm : MeasurableSet {p : E × ℝ | ‖p.1‖ < p.2 / 2} :=
    measurableSet_lt (continuous_norm.measurable.comp measurable_fst) (measurable_snd.div_const 2)
  have hA : MeasurableSet {p : E × ℝ | (a : ℝ) < p.2 ∧ ‖p.1‖ < p.2 / 2} :=
    (measurableSet_lt measurable_const measurable_snd).inter hm
  rw [← ENNReal.ofReal_coe_nnreal]
  simpa only [preimage, mem_Ioi, ofReal_lt_centralBallRadius_iff, mem_compl_iff,
    mem_singleton_iff] using measurable_coe hA (measurableSet_singleton 0).compl

/-- If `max R 0 < A`, then the balls of radius `ρ ≥ R` centred in `ball 0 (ρ / 2)` have positive
mass. -/
private theorem measure_ne_zero_of_ofReal_lt_centralBallRadius {R : ℝ}
    (h : ENNReal.ofReal R < μ.centralBallRadius) : μ {p | R ≤ p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0 :=
  mt (measure_mono_null (ofPred_subset_ofPred.2 fun _ hp ↦ ⟨hp.1.le, hp.2⟩))
    (ofReal_lt_centralBallRadius_iff.1 h)

/-- The ball of radius `A / 2` about the origin lies in the cluster of the origin. -/
theorem eball_centralBallRadius_subset_originCluster [NormedSpace ℝ E] (μ : Measure (E × ℝ)) :
    eball (0 : E) (μ.centralBallRadius / 2) ⊆ μ.originCluster := by
  intro x hx
  have h2 : ENNReal.ofReal (2 * ‖x‖) < μ.centralBallRadius := by
    rw [mem_eball, edist_zero_right, ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hx
    rwa [ENNReal.ofReal_mul zero_le_two, ofReal_norm, mul_comm, ENNReal.ofReal_ofNat]
  obtain ⟨R, -, hxR, hR⟩ := ENNReal.lt_iff_exists_real_btwn.1 h2
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hxR
  exact ball_half_subset_originCluster (measure_ne_zero_of_ofReal_lt_centralBallRadius hR)
    (mem_ball_zero_iff.2 (by linarith))

/-- The diameter of the cluster of the origin is at least the radius `A`. The topology must be
nontrivial: if all norms vanish, the diameter is `0`. -/
theorem centralBallRadius_le_clusterDiam [NormedSpace ℝ E] [NontrivialTopology E]
    (μ : Measure (E × ℝ)) : μ.centralBallRadius ≤ μ.clusterDiam := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨R, -, hcR, hR⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  exact hcR.trans_le (ofReal_le_clusterDiam (measure_ne_zero_of_ofReal_lt_centralBallRadius hR))

end CentralBallRadius

end MeasureTheory.Measure

/-! ### The law in a Poisson Boolean model -/

namespace TauCeti.Probability

/-- **The law of the radius `A`.** In a Poisson Boolean model, for every real `a`, the radius `A`
exceeds `max a 0` with probability `1 - exp (-γ ∫_{(a, ∞)} m(B(0, ρ / 2)) ν(dρ))`. For `a ≥ 0` this
is the event `A > a`, and for `a < 0` it is the event `A > 0`. -/
theorem IsPoissonRandomMeasure.measure_setOf_ofReal_lt_centralBallRadius {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {γ : ℝ≥0}
    {ν : Measure ℝ} [SFinite ν] {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (a : ℝ) :
    P {ω | ENNReal.ofReal a < (N ω).centralBallRadius} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ in Ioi a, m (ball 0 (ρ / 2)) ∂ν) := by
  simpa only [ofReal_lt_centralBallRadius_iff, dist_zero_left] using
    h.measure_lt_radius_and_dist_lt_ne_zero_eq_one_sub_expNeg 0 a

end TauCeti.Probability
