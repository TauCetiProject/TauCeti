/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Inequality
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# One ball covering a ball in the Poisson Boolean model

Let `m` be a measure on a real normed space `E` and `ν` a measure on `ℝ`, and consider the Poisson
Boolean model with intensity `γ • m.prod ν`: the open balls `ball c ρ` over the points `(c, ρ)` of
a Poisson random measure on `E × ℝ`. This file computes the probability that a single ball of the
model contains `ball 0 r`, and the law of the largest radius `ρ` of a ball centred in
`ball 0 (ρ / 2)`. Such a ball contains `ball 0 (ρ / 2)`, which therefore lies in the cluster of
the origin. So the two formulas bound the cluster from below, and they are how an infinite moment
of the radius makes the balls cover the space and makes the moments of the cluster infinite.

## Main definitions

* `MeasureTheory.Measure.innerRadius`: the supremum `A` of the radii `ρ` of the balls of a
  configuration which are centred in `ball 0 (ρ / 2)`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.measure_ball_subset_ball_ne_zero`: for `r > 0`, some
  ball contains `ball 0 r` with probability `1 - expNeg (γ ∫ m (closedBall 0 (ρ - r)) ν(dρ))`.
* `TauCeti.Probability.IsPoissonRandomMeasure.le_measure_ball_subset_ball_ne_zero`: for a Haar
  measure `m` in dimension `d`, and every `r`, this is at least
  `1 - expNeg (γ 2⁻ᵈ m (ball 0 1) ∫_{[2 r, ∞)} ρ ^ d ν(dρ))`.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_inner_ne_zero`: for every real `a`, some ball
  of radius `ρ > a` is centred in `ball 0 (ρ / 2)` with probability
  `1 - expNeg (γ ∫_{(a, ∞)} m (ball 0 (ρ / 2)) ν(dρ))`.
* `MeasureTheory.Measure.ofReal_lt_innerRadius_iff`: the last event is `{ENNReal.ofReal a < A}`.
* `MeasureTheory.Measure.eball_innerRadius_subset_originCluster`,
  `MeasureTheory.Measure.innerRadius_le_clusterDiam`: the ball of radius `A / 2` about the origin
  lies in its cluster, whose diameter is at least `A`.
* `TauCeti.booleanLaw_oneBall`: the three probabilities for the Boolean model `booleanLaw d γ ν`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: (12), in the proof of Lemma 3.9, for the lower bound.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: the proof of Lemma 10, for the radius `A` and its law.
-/

public section

open MeasureTheory Measure Metric Module Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### The intensity of the balls containing a ball -/

namespace MeasureTheory.Measure

section Intensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {r : ℝ}

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- For `r > 0`, the pairs `(c, ρ)` whose ball `ball c ρ` contains `ball 0 r` are those with
`‖c‖ ≤ ρ - r`. -/
private theorem setOf_ball_subset_ball_eq (hr : 0 < r) :
    {p : E × ℝ | ball (0 : E) r ⊆ ball p.1 p.2} = {p | ‖p.1‖ ≤ p.2 - r} := by
  ext p
  rw [mem_ofPred_eq, mem_ofPred_eq, TauCeti.ball_subset_ball_iff hr, dist_zero_left,
    le_sub_iff_add_le']

omit [Nontrivial E] in
/-- The set of balls containing `ball 0 r` is measurable. -/
theorem measurableSet_setOf_ball_subset_ball (r : ℝ) :
    MeasurableSet {p : E × ℝ | ball (0 : E) r ⊆ ball p.1 p.2} := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On a point, a ball contains `ball 0 r` when its radius is positive.
    have h : {p : E × ℝ | ball (0 : E) r ⊆ ball p.1 p.2} = {p | 0 < p.2} := by
      ext p
      refine ⟨fun hp ↦ pos_of_mem_ball (hp (mem_ball_self hr)), fun hp x _ ↦ ?_⟩
      exact Subsingleton.elim p.1 x ▸ mem_ball_self hp
    rw [h]
    exact measurableSet_lt measurable_const measurable_snd
  · rw [setOf_ball_subset_ball_eq hr]
    exact measurableSet_le measurable_fst.norm (measurable_snd.sub_const r)

/-- For `r > 0`, the balls containing `ball 0 r` have intensity
`∫⁻ ρ, m (closedBall 0 (ρ - r)) ∂ν`. -/
theorem prod_setOf_ball_subset_ball (m : Measure E) [SFinite m] (ν : Measure ℝ) [SFinite ν]
    (hr : 0 < r) :
    m.prod ν {p | ball (0 : E) r ⊆ ball p.1 p.2} = ∫⁻ ρ, m (closedBall 0 (ρ - r)) ∂ν := by
  rw [prod_apply_symm (measurableSet_setOf_ball_subset_ball r), setOf_ball_subset_ball_eq hr]
  refine lintegral_congr fun ρ ↦ congrArg m ?_
  ext c
  simp

end Intensity

section Inner

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- The set of balls of radius `ρ > a` centred in `ball 0 (ρ / 2)` is measurable. -/
theorem measurableSet_setOf_lt_and_norm_lt [OpensMeasurableSpace E] (a : ℝ) :
    MeasurableSet {p : E × ℝ | a < p.2 ∧ ‖p.1‖ < p.2 / 2} := by
  rw [ofPred_and]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (continuous_norm.measurable.comp measurable_fst)
      (measurable_snd.div_const 2))

/-- The balls of radius `ρ > a` centred in `ball 0 (ρ / 2)` have intensity
`∫⁻ ρ in Ioi a, m (ball 0 (ρ / 2)) ∂ν`. -/
theorem prod_setOf_lt_and_norm_lt [OpensMeasurableSpace E] (m : Measure E) [SFinite m]
    (ν : Measure ℝ) [SFinite ν] (a : ℝ) :
    m.prod ν {p | a < p.2 ∧ ‖p.1‖ < p.2 / 2} = ∫⁻ ρ in Ioi a, m (ball 0 (ρ / 2)) ∂ν := by
  rw [prod_apply_symm (measurableSet_setOf_lt_and_norm_lt a),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun ρ ↦ ?_
  by_cases h : a < ρ
  · rw [indicator_of_mem (mem_Ioi.2 h)]
    congr 1
    ext c
    simp [h]
  · simp [h]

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

variable [NormedSpace ℝ E]

/-- If a ball of radius `ρ > a` is centred in `ball 0 (ρ / 2)`, then it contains `ball 0 (a / 2)`,
which therefore lies in the cluster of the origin. -/
theorem ball_subset_originCluster {a : ℝ} (h : μ {p | a < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0) :
    ball (0 : E) (a / 2) ⊆ μ.originCluster := by
  rcases le_or_gt a 0 with ha | ha
  · simp [ball_eq_empty.2 (show a / 2 ≤ 0 by linarith)]
  rw [originCluster_def]
  refine (convex_ball (0 : E) (a / 2)).isPreconnected.subset_connectedComponentIn
    (mem_ball_self (by linarith)) (ball_subset_ballUnion fun h0 ↦ h (measure_mono_null ?_ h0))
  rintro p ⟨hp, hc⟩
  rw [mem_ofPred_eq, dist_zero_left]
  linarith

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
  exact ball_subset_originCluster hb (mem_ball_zero_iff.2 (by linarith))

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
  refine le_trans ?_ (ediam_mono (ball_subset_originCluster ha))
  refine ENNReal.ofReal_le_of_le_toReal (le_of_eq ?_)
  exact (mul_div_cancel₀ a two_ne_zero).symm.trans (diam_ball_eq (0 : E) (half_pos h0).le).symm

end MeasureTheory.Measure

/-! ### The probabilities -/

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0} {ν : Measure ℝ}

/-- A Poisson random measure charges a measurable set `A` with probability `1 - expNeg (Λ A)`. -/
theorem IsPoissonRandomMeasure.measure_apply_ne_zero_eq {X : Type*} [MeasurableSpace X]
    {N : Ω → Measure X} {Λ : Measure X} (h : IsPoissonRandomMeasure P N Λ) {A : Set X}
    (hA : MeasurableSet A) : P {ω | N ω A ≠ 0} = 1 - ENNReal.expNeg (Λ A) := by
  have := h.isProbabilityMeasure
  rw [← h.measure_apply_eq_zero_eq_expNeg hA]
  exact prob_compl_eq_one_sub
    ((measurable_coe hA).comp h.measurable (measurableSet_singleton 0))

/-- **One ball covering a ball.** For `r > 0`, some ball of the Poisson Boolean model contains
`ball 0 r` with probability `1 - expNeg (γ ∫ m (closedBall 0 (ρ - r)) ν(dρ))`. The space must be
nontrivial: on a point every ball of positive radius contains `ball 0 r`. -/
theorem IsPoissonRandomMeasure.measure_ball_subset_ball_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E] {m : Measure E}
    [SFinite m] [SFinite ν] {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) {r : ℝ} (hr : 0 < r) :
    P {ω | N ω {p | ball (0 : E) r ⊆ ball p.1 p.2} ≠ 0} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ, m (closedBall 0 (ρ - r)) ∂ν) := by
  rw [h.measure_apply_ne_zero_eq (measurableSet_setOf_ball_subset_ball r), smul_apply,
    prod_setOf_ball_subset_ball m ν hr, ENNReal.smul_def, smul_eq_mul]

/-- For every real `a`, some ball of radius `ρ > a` of the Poisson Boolean model has its centre in
`ball 0 (ρ / 2)` with probability `1 - expNeg (γ ∫_{(a, ∞)} m (ball 0 (ρ / 2)) ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_inner_ne_zero {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {m : Measure E} [SFinite m] [SFinite ν]
    {N : Ω → Measure (E × ℝ)} (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (a : ℝ) :
    P {ω | N ω {p | a < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ in Ioi a, m (ball 0 (ρ / 2)) ∂ν) := by
  rw [h.measure_apply_ne_zero_eq (measurableSet_setOf_lt_and_norm_lt a), smul_apply,
    prod_setOf_lt_and_norm_lt, ENNReal.smul_def, smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- For a Haar measure `m` in dimension `d`, the balls of radius `ρ / 2` about the origin,
integrated over a set of radii `ρ > 0`, give `2⁻ᵈ m (ball 0 1)` times the integral of `ρ ^ d`. -/
theorem setLIntegral_measure_ball_half (m : Measure E) [m.IsAddHaarMeasure] (ν : Measure ℝ)
    {s : Set ℝ} (hpos : ∀ ρ ∈ s, 0 < ρ) :
    ∫⁻ ρ in s, m (ball 0 (ρ / 2)) ∂ν =
      2⁻¹ ^ finrank ℝ E * m (ball 0 1) * ∫⁻ ρ in s, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν := by
  rw [← lintegral_const_mul _ (by fun_prop)]
  have hae : ∀ᵐ ρ ∂ν.restrict s, 0 < ρ := by
    have h0 : MeasurableSet {ρ : ℝ | ¬ 0 < ρ} :=
      (measurableSet_lt measurable_const measurable_id).compl
    have h1 : {ρ : ℝ | ¬ 0 < ρ} ∩ s = ∅ :=
      eq_empty_of_forall_notMem fun ρ hρ ↦ hρ.1 (hpos ρ hρ.2)
    rw [ae_iff, Measure.restrict_apply h0, h1, measure_empty]
  refine lintegral_congr_ae (hae.mono fun ρ hρ0 ↦ ?_)
  beta_reduce
  rw [addHaar_ball_of_pos m 0 (half_pos hρ0), ENNReal.ofReal_pow (by positivity), div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]
  ring

/-- For `ρ > 0` the ball of radius `ρ / 2` about the origin has measure `2⁻ᵈ m (ball 0 1) ρ ^ d`.
For every `ρ` this is at most the measure of the space. -/
private theorem mul_ofReal_pow_le_measure_univ (m : Measure E) [m.IsAddHaarMeasure] (ρ : ℝ) :
    2⁻¹ ^ finrank ℝ E * m (ball 0 1) * ENNReal.ofReal ρ ^ finrank ℝ E ≤ m univ := by
  have h : (2⁻¹ * ENNReal.ofReal ρ) ^ finrank ℝ E ≤ ENNReal.ofReal (max ρ 1) ^ finrank ℝ E := by
    refine pow_le_pow_left₀ zero_le ?_ _
    exact (mul_le_of_le_one_left zero_le (by simp)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left ρ 1))
  calc _ = (2⁻¹ * ENNReal.ofReal ρ) ^ finrank ℝ E * m (ball 0 1) := by ring
    _ ≤ ENNReal.ofReal (max ρ 1) ^ finrank ℝ E * m (ball 0 1) := by gcongr
    _ = m (ball 0 (max ρ 1)) := by
        rw [addHaar_ball_of_pos m 0 (lt_max_of_lt_right one_pos : 0 < max ρ 1),
          ENNReal.ofReal_pow (by positivity)]
    _ ≤ m univ := measure_mono (subset_univ _)

/-- **The lower bound for one ball covering a ball.** For a Haar measure `m` in dimension `d`, some
ball contains `ball 0 r` with probability at least
`1 - expNeg (γ 2⁻ᵈ m (ball 0 1) ∫_{[2 r, ∞)} ρ ^ d ν(dρ))`: a ball of radius `ρ ≥ 2 r` centred in
`ball 0 (ρ / 2)` contains `ball 0 r`. For `r ≤ 0` the ball `ball 0 r` is empty, and the bound says
that there is a ball. -/
theorem IsPoissonRandomMeasure.le_measure_ball_subset_ball_ne_zero [SFinite ν]
    {N : Ω → Measure (E × ℝ)} (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (r : ℝ) :
    1 - (ENNReal.expNeg (γ * (2⁻¹ ^ finrank ℝ E * m (ball 0 1) *
        ν.radiusTail (finrank ℝ E) (2 * r))) : ℝ≥0∞) ≤
      P {ω | N ω {p | ball (0 : E) r ⊆ ball p.1 p.2} ≠ 0} := by
  -- A measurable set of balls containing `ball 0 r` with a large enough intensity.
  obtain ⟨A, hA, hsub, hle⟩ : ∃ A : Set (E × ℝ), MeasurableSet A ∧
      A ⊆ {p | ball (0 : E) r ⊆ ball p.1 p.2} ∧
      2⁻¹ ^ finrank ℝ E * m (ball 0 1) * ν.radiusTail (finrank ℝ E) (2 * r) ≤ m.prod ν A := by
    rw [radiusTail_def, ← lintegral_const_mul _ (by fun_prop)]
    rcases le_or_gt r 0 with hr | hr
    · refine ⟨univ, .univ, fun p _ ↦ by simp [ball_eq_empty.2 hr], ?_⟩
      rw [← univ_prod_univ, prod_prod, ← lintegral_const]
      exact (setLIntegral_le_lintegral _ _).trans
        (lintegral_mono fun ρ ↦ mul_ofReal_pow_le_measure_univ m ρ)
    · have hm : MeasurableSet {p : E × ℝ | p.2 ∈ Ici (2 * r) ∧ ‖p.1‖ < p.2 / 2} :=
        (measurable_snd measurableSet_Ici).inter
          (measurableSet_lt measurable_fst.norm (measurable_snd.div_const 2))
      refine ⟨_, hm, fun p hp ↦ ball_subset_ball' ?_, ?_⟩
      · rw [dist_zero_left]
        linarith [hp.2, mem_Ici.1 hp.1]
      · rw [lintegral_const_mul _ (by fun_prop), ← setLIntegral_measure_ball_half m ν
          fun ρ hρ ↦ (show 0 < 2 * r by positivity).trans_le hρ,
          prod_apply_symm hm, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_mono fun ρ ↦ ?_
        by_cases hρ : ρ ∈ Ici (2 * r)
        · rw [indicator_of_mem hρ]
          exact measure_mono fun c hc ↦ ⟨hρ, mem_ball_zero_iff.1 hc⟩
        · simp [hρ]
  refine le_trans ?_ (measure_mono (s := {ω | N ω A ≠ 0}) fun ω hω h0 ↦
    hω (measure_mono_null hsub h0))
  rw [h.measure_apply_ne_zero_eq hA, smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.monotone_one_sub_expNeg (mul_le_mul_right hle _)

end TauCeti.Probability

/-! ### The Boolean model on `ℝ^d` -/

namespace TauCeti

/-- **One ball covering a ball in the Boolean model** on `ℝ^d`, `d ≥ 1`. For `r > 0`, some ball
contains `ball 0 r` with probability `1 - expNeg (γ ∫ λ_d(closedBall 0 (ρ - r)) ν(dρ))`, which is at
least `1 - expNeg (γ 2⁻ᵈ λ_d(ball 0 1) ∫_{[2 r, ∞)} ρ ^ d ν(dρ))`; and for every real `a`, some ball
of radius `ρ > a` is centred in `ball 0 (ρ / 2)` with probability
`1 - expNeg (γ ∫_{(a, ∞)} λ_d(ball 0 (ρ / 2)) ν(dρ))`. -/
theorem booleanLaw_oneBall {d : ℕ} (hd : 1 ≤ d) (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν] {r : ℝ}
    (hr : 0 < r) (a : ℝ) :
    booleanLaw d γ ν {μ | μ {p | ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ ball p.1 p.2} ≠ 0} =
        1 - ENNReal.expNeg
          (γ * ∫⁻ ρ, volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (ρ - r)) ∂ν) ∧
      1 - (ENNReal.expNeg (γ * (2⁻¹ ^ d * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ν.radiusTail d (2 * r))) : ℝ≥0∞) ≤
        booleanLaw d γ ν {μ | μ {p | ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ ball p.1 p.2} ≠ 0} ∧
      booleanLaw d γ ν
          {μ | μ {p : EuclideanSpace ℝ (Fin d) × ℝ | a < p.2 ∧ ‖p.1‖ < p.2 / 2} ≠ 0} =
        1 - ENNReal.expNeg
          (γ * ∫⁻ ρ in Ioi a, volume (ball (0 : EuclideanSpace ℝ (Fin d)) (ρ / 2)) ∂ν) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := isPoissonRandomMeasure_booleanLaw d γ ν
  have hle := h.le_measure_ball_subset_ball_ne_zero r
  rw [finrank_euclideanSpace_fin] at hle
  exact ⟨h.measure_ball_subset_ball_ne_zero hr, hle, h.measure_inner_ne_zero a⟩

end TauCeti
