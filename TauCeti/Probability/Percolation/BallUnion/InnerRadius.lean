/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Covering

/-!
# The largest ball around the origin in a union of balls

Read a configuration `μ : Measure (E × ℝ)` as a family of open balls `ball c ρ`. A ball which is
centred in `ball 0 (ρ / 2)` contains `ball 0 (ρ / 2)`, so that ball lies in the cluster of the
origin. This file studies the supremum `A` of the radii of these balls. It bounds the cluster of
the origin from below, by `ball 0 (A / 2) ⊆ μ.originCluster` and `A ≤ μ.clusterDiam`, and in a
Poisson Boolean model its law is explicit.

## Main definitions

* `MeasureTheory.Measure.innerRadius`: the supremum `A` of the radii `ρ` of the balls of a
  configuration which are centred in `ball 0 (ρ / 2)`.

## Main results

* `MeasureTheory.Measure.ofReal_lt_innerRadius_iff`: `A` exceeds the real number `a` exactly when
  the balls of radius `ρ > a` centred in `ball 0 (ρ / 2)` have positive mass.
* `MeasureTheory.Measure.measurable_innerRadius`, `MeasureTheory.Measure.innerRadius_mono`:
  the radius is measurable and increases when the configuration grows.
* `MeasureTheory.Measure.eball_innerRadius_subset_originCluster`,
  `MeasureTheory.Measure.innerRadius_le_clusterDiam`: the ball of radius `A / 2` about the origin
  lies in its cluster, whose diameter is at least `A`.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_setOf_ofReal_lt_innerRadius`: in a
  Poisson Boolean model, `A > a` has probability
  `1 - expNeg (γ ∫_{(a, ∞)} m (ball 0 (ρ / 2)) ν(dρ))`.

## References

* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: the proof of Lemma 10, for the radius `A` and its law.
-/

public section

open MeasureTheory Measure Metric Module Set TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

section Inner

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-! ### The largest radius of a ball centred well inside itself -/

/-- The supremum `A` of the radii `ρ` of the balls of the configuration `μ` which are centred in
`ball 0 (ρ / 2)`, up to balls of mass `0`; it is `0` when there is none. -/
noncomputable def innerRadius (μ : Measure (E × ℝ)) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (_ : μ {p | a < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0), ENNReal.ofReal a

theorem innerRadius_def (μ : Measure (E × ℝ)) :
    μ.innerRadius = ⨆ (a : ℝ) (_ : μ {p | a < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0), ENNReal.ofReal a :=
  (rfl)

@[simp]
theorem innerRadius_zero : (0 : Measure (E × ℝ)).innerRadius = 0 := by simp [innerRadius_def]

variable {μ : Measure (E × ℝ)}

/-- For every real `a`, the radius `A` exceeds `a` exactly when the balls of radius `ρ > a` centred
in `ball 0 (ρ / 2)` have positive mass. For `a < 0` these are all the balls of positive radius
centred in `ball 0 (ρ / 2)`. -/
theorem ofReal_lt_innerRadius_iff {a : ℝ} :
    ENNReal.ofReal a < μ.innerRadius ↔ μ {p | a < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0 := by
  -- Since the radii are positive, `a` can be replaced by `max a 0`.
  have hset (b : ℝ) : {p : E × ℝ | b < p.2 ∧ ‖p.1‖ < p.2 / 2} =
      {p | max b 0 < p.2 ∧ ‖p.1‖ < p.2 / 2} := by
    ext p
    simp only [mem_ofPred_eq, and_congr_left_iff, max_lt_iff]
    exact fun hp ↦ ⟨fun h ↦ ⟨h, by linarith [norm_nonneg p.1]⟩, And.left⟩
  rw [innerRadius_def]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := lt_iSup_iff.1 h
    obtain ⟨hb, hab⟩ := lt_iSup_iff.1 hb
    exact fun h0 ↦ hb (measure_mono_null (ofPred_subset_ofPred.2 fun p hp ↦
      ⟨(ENNReal.ofReal_lt_ofReal_iff'.1 hab).1.trans hp.1, hp.2⟩) h0)
  · intro h
    rw [hset a] at h
    -- Some `b > max a 0` still leaves positive mass, by continuity of the measure from below.
    obtain ⟨n, hn⟩ : ∃ n : ℕ, μ {p | max a 0 + 1 / (n + 1 : ℝ) < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0 := by
      by_contra! h0
      refine h (measure_mono_null (fun p hp ↦ ?_) (measure_iUnion_null h0))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp.1)
      exact mem_iUnion.2 ⟨n, by linarith, hp.2⟩
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun (b : ℝ)
      (_ : μ {p | b < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0) ↦ ENNReal.ofReal b) _ hn)
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [le_max_right a 0])).2
      (by linarith [le_max_left a 0])

/-- The largest inner-ball radius grows when the configuration grows. -/
@[gcongr]
theorem innerRadius_mono {ν : Measure (E × ℝ)} (h : μ ≤ ν) :
    μ.innerRadius ≤ ν.innerRadius := by
  rw [innerRadius_def, innerRadius_def]
  exact iSup₂_le fun a ha ↦ le_iSup₂ (f := fun (b : ℝ)
    (_ : ν {p | b < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0) ↦ ENNReal.ofReal b) a
    (fun hz ↦ ha (le_antisymm ((h _).trans (le_of_eq hz)) bot_le))

/-- The largest inner-ball radius is a measurable function of the configuration. -/
@[fun_prop]
theorem measurable_innerRadius [OpensMeasurableSpace E] :
    Measurable (innerRadius : Measure (E × ℝ) → ℝ≥0∞) := by
  refine measurable_of_Ioi fun t ↦ ?_
  rcases eq_or_ne t ∞ with rfl | ht
  · simp
  lift t to ℝ≥0 using ht with a ha
  have hm : MeasurableSet {p : E × ℝ | ‖p.1‖ < p.2 / 2} :=
    measurableSet_lt (continuous_norm.measurable.comp measurable_fst) (measurable_snd.div_const 2)
  have hA : MeasurableSet {p : E × ℝ | (a : ℝ) < p.2 ∧ ‖p.1‖ < p.2 / 2} :=
    (measurableSet_lt measurable_const measurable_snd).inter hm
  rw [← ENNReal.ofReal_coe_nnreal]
  simpa only [preimage, mem_Ioi, ofReal_lt_innerRadius_iff, mem_compl_iff, mem_singleton_iff] using
    measurable_coe hA (measurableSet_singleton 0).compl

variable [NormedSpace ℝ E]

/-- A ball of radius `ρ > a` centred in `ball 0 (ρ / 2)` contains `ball 0 (a / 2)`, which therefore
lies in the cluster of the origin. -/
private theorem ball_half_subset_originCluster {a : ℝ}
    (h : μ {p | a < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0) : ball (0 : E) (a / 2) ⊆ μ.originCluster :=
  ball_subset_originCluster fun h0 ↦ h <| measure_mono_null (fun p hp ↦ by
    simp only [mem_ofPred_eq] at hp ⊢
    linarith [hp.1, hp.2]) h0

/-- The ball of radius `A / 2` about the origin lies in the cluster of the origin. -/
theorem eball_innerRadius_subset_originCluster (μ : Measure (E × ℝ)) :
    eball (0 : E) (μ.innerRadius / 2) ⊆ μ.originCluster := by
  intro x hx
  have h2 : ENNReal.ofReal (2 * ‖x‖) < μ.innerRadius := by
    rw [mem_eball, edist_zero_right, ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hx
    rwa [ENNReal.ofReal_mul zero_le_two, ofReal_norm, mul_comm, ENNReal.ofReal_ofNat]
  rw [innerRadius_def] at h2
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 h2
  obtain ⟨hb, hxb⟩ := lt_iSup_iff.1 hb
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hxb
  exact ball_half_subset_originCluster hb (mem_ball_zero_iff.2 (by linarith))

end Inner

/-- The diameter of the cluster of the origin is at least the radius `A`. The space must be
nontrivial: on a point the diameter is `0`. -/
theorem innerRadius_le_clusterDiam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] (μ : Measure (E × ℝ)) : μ.innerRadius ≤ μ.clusterDiam := by
  rw [innerRadius_def]
  refine iSup₂_le fun a ha ↦ ?_
  rcases le_or_gt a 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  rw [clusterDiam_def]
  refine le_trans ?_ (ediam_mono (ball_half_subset_originCluster ha))
  refine ENNReal.ofReal_le_of_le_toReal (le_of_eq ?_)
  exact (mul_div_cancel₀ a two_ne_zero).symm.trans (diam_ball_eq (0 : E) (half_pos h0).le).symm

end MeasureTheory.Measure

/-! ### The law in a Poisson Boolean model -/

namespace TauCeti.Probability

/-- **The law of the radius `A`.** In a Poisson Boolean model, for every real `a`, the radius `A`
exceeds `a` with probability `1 - exp (-γ ∫_{(a, ∞)} m(B(0, ρ / 2)) ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_setOf_ofReal_lt_innerRadius {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
    {ν : Measure ℝ} [SFinite ν] {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (a : ℝ) :
    P {ω | ENNReal.ofReal a < (N ω).innerRadius} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ in Ioi a, m (ball 0 (ρ / 2)) ∂ν) := by
  simpa only [ofReal_lt_innerRadius_iff, dist_zero_left] using
    h.measure_lt_radius_and_dist_lt_ne_zero_eq_one_sub_expNeg 0 a

end TauCeti.Probability
