/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LowerBound

/-!
# Infinite moments of the cluster in the Poisson Boolean model

Let `D`, `|C|` and `#C` be the diameter, the volume and the number of balls of the cluster of the
origin in the Poisson Boolean model on `ℝ^d`, `d ≥ 1`, with intensity `γ` and finite radius law `ν`.
This file proves that, for `s > 0`, the moments `E D ^ s`, `E |C| ^ (s / d)` and `E #C ^ (s / d)`
are infinite at every positive intensity, however small, when `ν` has an infinite moment of order
`d + s`.

One large ball near the origin is enough. If some ball `ball c ρ` has `ρ ≥ R` and `‖c‖ < ρ / 2`,
then the cluster contains `ball 0 (R / 2)`, so `D ≥ R` and `|C|` is at least a constant times
`R ^ d`. The function `ρ ^ s` on the balls with `‖c‖ < ρ / 2` integrates against the intensity to a
constant times the moment of `ν` of order `d + s`, and so its largest value at the balls of the
model has infinite mean. For `#C` the centres of the balls of bounded radius are counted: they are
independent of the large balls, and for large `R` at least a constant times `R ^ d` of them lie in
`ball 0 (R / 2)` with probability at least `1 / 2`.

The covering case, in which `ν` has an infinite moment of order `d`, needs no separate argument.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_clusterDiam_rpow_eq_top`,
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_clusterVolume_rpow_eq_top`,
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_clusterBallCount_rpow_eq_top`: the three
  moments are infinite for a Poisson random measure on the balls of a real normed space of finite
  positive dimension.
* `TauCeti.lintegral_clusterDiam_rpow_booleanLaw_eq_top`,
  `TauCeti.lintegral_clusterVolume_rpow_booleanLaw_eq_top`,
  `TauCeti.lintegral_clusterBallCount_rpow_booleanLaw_eq_top`: the same for the Boolean model on
  `ℝ^d`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Theorem 2.2 and Lemma 3.9, for the diameter.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: Theorem 2 and Lemmas 7 and 10, for the three moments.
-/

public section

open MeasureTheory Measure Metric Module ProbabilityTheory Set Filter

open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The pairs `(c, r)` with `‖c‖ < r / 2` and `R ≤ r`. Each of the balls `ball c r` contains
`ball 0 (R / 2)`. -/
private def largeBalls (E : Type*) [NormedAddCommGroup E] (R : ℝ) : Set (E × ℝ) :=
  {p | ‖p.1‖ < p.2 / 2 ∧ R ≤ p.2}

private theorem measurableSet_largeBalls [OpensMeasurableSpace E] (R : ℝ) :
    MeasurableSet (largeBalls E R) :=
  (measurableSet_lt measurable_fst.norm (measurable_snd.div_const 2)).inter
    (measurableSet_le measurable_const measurable_snd)

variable [NormedSpace ℝ E]

/-- One large ball near the origin puts `ball 0 (R / 2)` in the cluster of the origin. -/
private theorem ball_subset_originCluster_of_largeBalls {μ : Measure (E × ℝ)} {R : ℝ}
    (h : μ (largeBalls E R) ≠ 0) : ball 0 (R / 2) ⊆ μ.originCluster :=
  ball_subset_originCluster fun h0 ↦ h <| measure_mono_null (fun p hp ↦ by
    rw [mem_ofPred_eq]
    linarith [hp.1, hp.2]) h0

/-- If a finite measure on the radii has an infinite moment of positive order `q`, then the moment
restricted to large radii is infinite. -/
private theorem setLIntegral_ofReal_rpow_eq_top {ν : Measure ℝ} [IsFiniteMeasure ν] {s q : ℝ}
    (hs : 0 < s) (hq : 0 < q) (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ q ∂ν = ∞) (t : ℝ≥0) :
    ∫⁻ ρ in {ρ : ℝ | 0 < ρ ∧ (t : ℝ≥0∞) ≤ ENNReal.ofReal ρ ^ s}, ENNReal.ofReal ρ ^ q ∂ν = ∞ := by
  have hG : MeasurableSet {ρ : ℝ | 0 < ρ ∧ (t : ℝ≥0∞) ≤ ENNReal.ofReal ρ ^ s} :=
    measurableSet_Ioi.inter
      (measurableSet_le measurable_const (ENNReal.measurable_ofReal.pow_const s))
  rw [← lintegral_add_compl _ hG, ENNReal.add_eq_top] at hν
  refine hν.resolve_right (ne_top_of_le_ne_top (b := ((t : ℝ≥0∞) ^ s⁻¹) ^ q * ν univ) ?_ ?_)
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hs.le) ENNReal.coe_ne_top)) (measure_ne_top _ _)
  · refine (setLIntegral_mono' hG.compl fun ρ hρ ↦ ?_).trans
      ((setLIntegral_const _ _).trans_le (mul_le_mul_right (measure_mono (subset_univ _)) _))
    rcases le_or_gt ρ 0 with h0 | h0
    · simp [ENNReal.ofReal_of_nonpos h0, hq]
    · refine ENNReal.rpow_le_rpow ((ENNReal.le_rpow_inv_iff hs).2 ?_) hq.le
      exact (not_le.1 fun h ↦ hρ ⟨h0, h⟩).le

variable [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ} {s : ℝ}

/-- The function `r ^ s` on the balls with `‖c‖ < r / 2` has an infinite integral against the
intensity of the Boolean model, over the set where it is at least `t`. -/
private theorem setLIntegral_indicator_largeBalls_eq_top [IsFiniteMeasure ν] (hγ : γ ≠ 0)
    (hs : 0 < s) (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν = ∞) (t : ℝ≥0) :
    ∫⁻ p in {p | (t : ℝ≥0∞) ≤ (largeBalls E 0).indicator (fun p ↦ ENNReal.ofReal p.2 ^ s) p},
      (largeBalls E 0).indicator (fun p ↦ ENNReal.ofReal p.2 ^ s) p ∂(γ • m.prod ν) = ∞ := by
  set f : E × ℝ → ℝ≥0∞ := (largeBalls E 0).indicator fun p ↦ ENNReal.ofReal p.2 ^ s
  have hf : Measurable f := Measurable.indicator (by fun_prop) (measurableSet_largeBalls 0)
  have hS : MeasurableSet {p | (t : ℝ≥0∞) ≤ f p} := measurableSet_le measurable_const hf
  set G := {ρ : ℝ | 0 < ρ ∧ (t : ℝ≥0∞) ≤ ENNReal.ofReal ρ ^ s}
  have hG : MeasurableSet G :=
    measurableSet_Ioi.inter
      (measurableSet_le measurable_const (ENNReal.measurable_ofReal.pow_const s))
  have hC : m (ball 0 (1 / 2)) ≠ 0 := (measure_ball_pos m 0 (by norm_num)).ne'
  rw [← lintegral_indicator hS, lintegral_smul_measure,
    lintegral_prod_symm' _ (hf.indicator hS), ENNReal.smul_def, smul_eq_mul]
  refine ENNReal.mul_eq_top.2 (.inl ⟨by simpa using hγ, top_unique ?_⟩)
  calc ∞ = m (ball 0 (1 / 2)) * ∫⁻ ρ in G, ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν := by
        rw [setLIntegral_ofReal_rpow_eq_top hs (by positivity) hν t, ENNReal.mul_top hC]
    _ = ∫⁻ ρ in G, m (ball 0 (1 / 2)) * ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν :=
        (lintegral_const_mul _ (by fun_prop)).symm
    _ ≤ ∫⁻ ρ in G, ∫⁻ c, {p | (t : ℝ≥0∞) ≤ f p}.indicator f (c, ρ) ∂m ∂ν := by
        refine setLIntegral_mono' hG fun ρ hρ ↦ ?_
        calc m (ball 0 (1 / 2)) * ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s)
            = ∫⁻ _ in ball (0 : E) (ρ * (1 / 2)), ENNReal.ofReal ρ ^ s ∂m := by
              rw [setLIntegral_const, addHaar_ball_mul_of_pos m 0 hρ.1,
                ENNReal.rpow_add_of_nonneg _ _ (Nat.cast_nonneg _) hs.le, ENNReal.rpow_natCast,
                ENNReal.ofReal_pow hρ.1.le]
              ring
          _ ≤ ∫⁻ c in ball (0 : E) (ρ * (1 / 2)), {p | (t : ℝ≥0∞) ≤ f p}.indicator f (c, ρ) ∂m := by
              refine setLIntegral_mono' measurableSet_ball fun c hc ↦ ?_
              have hmem : (c, ρ) ∈ largeBalls E 0 :=
                ⟨by simpa [div_eq_mul_inv] using hc, hρ.1.le⟩
              have hval : f (c, ρ) = ENNReal.ofReal ρ ^ s := indicator_of_mem hmem _
              rw [indicator_of_mem (by rw [mem_ofPred_eq, hval]; exact hρ.2), hval]
          _ ≤ _ := setLIntegral_le_lintegral _ _
    _ ≤ _ := setLIntegral_le_lintegral _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (E × ℝ)}

/-- **Comparison with one large ball.** If the probability that `Y ≥ a * R ^ k` is, for large `R`,
at least a fixed multiple of the probability that some ball `ball c r` has `r ≥ R` and
`‖c‖ < r / 2`, then `Y` has an infinite moment of order `s / k`. -/
private theorem IsPoissonRandomMeasure.lintegral_rpow_eq_top_of_largeBalls [IsFiniteMeasure ν]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hγ : γ ≠ 0) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν = ∞) {Y : Ω → ℝ≥0∞}
    (hY : AEMeasurable Y P) {k : ℕ} (hk : k ≠ 0) {a c : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞)
    (hc : c ≠ 0) (hle : ∀ᶠ R : ℝ in atTop, c * P {ω | N ω (largeBalls E R) ≠ 0} ≤
      P {ω | a * ENNReal.ofReal R ^ k ≤ Y ω}) :
    ∫⁻ ω, Y ω ^ (s / k) ∂P = ∞ := by
  have hk' : (0 : ℝ) < k := by positivity
  have hsk : 0 < s / k := by positivity
  have key : ∫⁻ ω, (Y ω / a) ^ (s / k) ∂P = ∞ := by
    refine h.lintegral_eq_top_of_eventually_mul_measure_le
      (Measurable.indicator (by fun_prop) (measurableSet_largeBalls 0))
      (setLIntegral_indicator_largeBalls_eq_top hγ hs hν) (by fun_prop) hc ?_
    filter_upwards [(tendsto_rpow_atTop (inv_pos.2 hs)).eventually hle, eventually_gt_atTop 0]
      with t ht ht0
    have hR : 0 < t ^ s⁻¹ := by positivity
    have hRs : ENNReal.ofReal (t ^ s⁻¹) ^ s = ENNReal.ofReal t := by
      rw [ENNReal.ofReal_rpow_of_pos hR, Real.rpow_inv_rpow ht0.le hs.ne']
    -- Where the function is at least `t > 0`, the radius is at least `t ^ (1 / s)`.
    have hsub : {p | ENNReal.ofReal t ≤ (largeBalls E 0).indicator
        (fun p ↦ ENNReal.ofReal p.2 ^ s) p} ⊆ largeBalls E (t ^ s⁻¹) := fun p hp ↦ by
      rw [mem_ofPred_eq] at hp
      have hmem : p ∈ largeBalls E 0 := by
        by_contra hp'
        rw [indicator_of_notMem hp', nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hp
        exact hp.not_gt ht0
      rw [indicator_of_mem hmem, ← hRs, ENNReal.rpow_le_rpow_iff hs] at hp
      exact ⟨hmem.1, (ENNReal.ofReal_le_ofReal_iff hmem.2).1 hp⟩
    refine (mul_le_mul_right (measure_mono fun ω hω ↦ mt (measure_mono_null hsub) hω) c).trans
      (ht.trans (measure_mono fun ω hω ↦ ?_))
    rw [mem_ofPred_eq] at hω ⊢
    rw [← hRs, ← mul_div_cancel₀ s hk'.ne', ENNReal.rpow_mul, ENNReal.rpow_natCast,
      mul_div_cancel₀ s hk'.ne']
    refine ENNReal.rpow_le_rpow ?_ hsk.le
    rwa [ENNReal.le_div_iff_mul_le (.inl ha0) (.inl ha), mul_comm]
  simp_rw [ENNReal.div_rpow_of_nonneg _ _ hsk.le, ENNReal.div_eq_inv_mul] at key
  have hinv : (a ^ (s / k))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp [ha0, ha])
  rw [lintegral_const_mul' _ _ hinv, ENNReal.mul_eq_top] at key
  exact key.elim (·.2) fun h1 ↦ absurd h1.1 hinv

omit [FiniteDimensional ℝ E] in
/-- If the balls of radius at most `a < R` centred in `ball 0 (R / 2)` have mean number at least
`8`, then at least half of this number of balls are centred in the cluster of the origin with
probability at least half of that of a large ball: the two families of balls are independent. -/
private theorem IsPoissonRandomMeasure.half_mul_measure_largeBalls_le {Λ : Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N Λ) {a R : ℝ} (haR : a < R)
    (h8 : 8 ≤ Λ (ball 0 (R / 2) ×ˢ Iic a)) :
    1 / 2 * P {ω | N ω (largeBalls E R) ≠ 0} ≤
      P {ω | Λ (ball 0 (R / 2) ×ˢ Iic a) / 2 ≤ (N ω).clusterBallCount} := by
  set A : Set (E × ℝ) := ball 0 (R / 2) ×ˢ Iic a
  have hA : MeasurableSet A := measurableSet_ball.prod measurableSet_Iic
  have hind := (h.indepFun_restrict (measurableSet_largeBalls (E := E) R) hA
    (disjoint_left.2 fun p hp hpA ↦ (haR.trans_le hp.2).not_ge hpA.2)).comp
      (measurable_coe (measurableSet_largeBalls R)) (measurable_coe hA)
  simp only [Function.comp_def, restrict_apply_self] at hind
  calc 1 / 2 * P {ω | N ω (largeBalls E R) ≠ 0}
      ≤ P {ω | Λ A / 2 ≤ N ω A} * P {ω | N ω (largeBalls E R) ≠ 0} := by
        gcongr
        exact h.half_le_measure_half_le_apply hA h8
    _ = P ({ω | N ω (largeBalls E R) ≠ 0} ∩ {ω | Λ A / 2 ≤ N ω A}) := by
        rw [mul_comm]
        exact (hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 0).compl
          measurableSet_Ici).symm
    _ ≤ P {ω | Λ A / 2 ≤ (N ω).clusterBallCount} := by
        refine measure_mono fun ω ⟨hω, hωA⟩ ↦ ?_
        rw [mem_ofPred_eq, clusterBallCount_def]
        exact hωA.trans (measure_mono fun p (hp : p ∈ A) ↦
          ball_subset_originCluster_of_largeBalls hω hp.1)

variable [Nontrivial E]

/-- **Infinite moments of the diameter.** In a Poisson Boolean model of positive intensity in
dimension `d ≥ 1`, the diameter of the cluster of the origin has an infinite moment of order `s > 0`
when the radius law is finite with an infinite moment of order `d + s`. -/
theorem IsPoissonRandomMeasure.lintegral_clusterDiam_rpow_eq_top [IsFiniteMeasure ν]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hγ : γ ≠ 0) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν = ∞) :
    ∫⁻ ω, (N ω).clusterDiam ^ s ∂P = ∞ := by
  have hD : Measurable fun ω ↦ (N ω).clusterDiam := measurable_clusterDiam.comp h.measurable
  simpa using h.lintegral_rpow_eq_top_of_largeBalls hγ hs hν hD.aemeasurable one_ne_zero
    one_ne_zero ENNReal.one_ne_top one_ne_zero <| (eventually_ge_atTop 0).mono fun R hR ↦ by
      rw [one_mul]
      refine measure_mono fun ω hω ↦ ?_
      have hdiam := diam_ball_eq (0 : E) (by positivity : 0 ≤ R / 2)
      rw [mul_div_cancel₀ R two_ne_zero] at hdiam
      rw [mem_ofPred_eq, one_mul, pow_one, ← hdiam, clusterDiam_def]
      exact ENNReal.ofReal_toReal_le.trans
        (ediam_mono (ball_subset_originCluster_of_largeBalls hω))

/-- **Infinite moments of the number of balls.** In a Poisson Boolean model of positive intensity in
dimension `d ≥ 1`, the number of balls centred in the cluster of the origin has an infinite moment
of order `s / d`, for `s > 0`, when the radius law is finite with an infinite moment of order
`d + s`. -/
theorem IsPoissonRandomMeasure.lintegral_clusterBallCount_rpow_eq_top [IsFiniteMeasure ν]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hγ : γ ≠ 0) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν = ∞) :
    ∫⁻ ω, (N ω).clusterBallCount ^ (s / finrank ℝ E) ∂P = ∞ := by
  have hC : Measurable fun ω ↦ (N ω).clusterBallCount :=
    measurable_clusterBallCount.comp h.measurable
  -- The radii at most `n` have positive mass; `b * R ^ d` is the mean number of the centres of
  -- such balls in `ball 0 (R / 2)`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ν (Iic (n : ℝ)) ≠ 0 := by
    by_contra! h0
    have : ν = 0 := measure_univ_eq_zero.1 <|
      measure_mono_null (fun x _ ↦ mem_iUnion.2 (exists_nat_ge x)) (measure_iUnion_null h0)
    simp [this] at hν
  set b : ℝ≥0∞ := γ * (m (ball 0 (1 / 2)) * ν (Iic (n : ℝ)))
  have hb0 : b ≠ 0 := mul_ne_zero (by simpa using hγ)
    (mul_ne_zero (measure_ball_pos m 0 (by norm_num)).ne' hn)
  have hb : b ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _))
  refine h.lintegral_rpow_eq_top_of_largeBalls hγ hs hν hC.aemeasurable finrank_pos.ne'
    (a := b / 2) (c := 1 / 2) (by simp [hb0]) (ENNReal.div_ne_top hb two_ne_zero) (by simp) ?_
  filter_upwards [eventually_gt_atTop (n : ℝ), eventually_ge_atTop 1,
    eventually_ge_atTop (8 / b).toReal] with R hRn hR1 hR8
  have hΛ : (γ • m.prod ν) (ball 0 (R / 2) ×ˢ Iic (n : ℝ)) =
      b * ENNReal.ofReal R ^ finrank ℝ E := by
    rw [smul_apply, prod_prod, ENNReal.smul_def, smul_eq_mul, div_eq_mul_one_div R,
      addHaar_ball_mul_of_pos m 0 (by positivity), ENNReal.ofReal_pow (by positivity)]
    ring
  have h8 : 8 ≤ (γ • m.prod ν) (ball 0 (R / 2) ×ˢ Iic (n : ℝ)) := by
    rw [hΛ, mul_comm, ← ENNReal.div_le_iff hb0 hb]
    calc 8 / b ≤ ENNReal.ofReal R :=
          (ENNReal.le_ofReal_iff_toReal_le (ENNReal.div_ne_top (by simp) hb0) (by positivity)).2 hR8
      _ ≤ ENNReal.ofReal R ^ finrank ℝ E :=
          le_self_pow₀ (ENNReal.one_le_ofReal.2 hR1) finrank_pos.ne'
  refine (h.half_mul_measure_largeBalls_le hRn h8).trans (measure_mono fun ω hω ↦ ?_)
  rwa [mem_ofPred_eq, ← ENNReal.mul_div_right_comm, ← hΛ]

/-- **Infinite moments of the volume.** In a Poisson Boolean model of positive intensity in
dimension `d ≥ 1`, the volume of the cluster of the origin has an infinite moment of order `s / d`,
for `s > 0`, when the radius law is finite with an infinite moment of order `d + s`. -/
theorem IsPoissonRandomMeasure.lintegral_clusterVolume_rpow_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {N : Ω → Measure (E × ℝ)} [IsFiniteMeasure ν]
    (h : IsPoissonRandomMeasure P N (γ • (volume : Measure E).prod ν)) (hγ : γ ≠ 0) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν = ∞) :
    ∫⁻ ω, (N ω).clusterVolume ^ (s / finrank ℝ E) ∂P = ∞ := by
  have hV : Measurable fun ω ↦ (N ω).clusterVolume := measurable_clusterVolume.comp h.measurable
  refine h.lintegral_rpow_eq_top_of_largeBalls hγ hs hν hV.aemeasurable finrank_pos.ne'
    (a := volume (ball (0 : E) (1 / 2))) (measure_ball_pos _ _ (by norm_num)).ne'
    measure_ball_lt_top.ne one_ne_zero <| (eventually_gt_atTop 0).mono fun R hR ↦ ?_
  rw [one_mul]
  refine measure_mono fun ω hω ↦ ?_
  rw [mem_ofPred_eq, mul_comm, ← ENNReal.ofReal_pow hR.le, ← addHaar_ball_mul_of_pos volume 0 hR,
    mul_one_div, clusterVolume_def]
  exact measure_mono (ball_subset_originCluster_of_largeBalls hω)

end TauCeti.Probability

namespace TauCeti

open TauCeti.Probability

variable {d : ℕ} {γ : ℝ≥0} {ν : Measure ℝ} [IsFiniteMeasure ν] {s : ℝ}

/-- **Infinite moments of the diameter in the Boolean model.** In dimension `d ≥ 1` and at every
positive intensity, the diameter of the cluster of the origin has an infinite moment of order
`s > 0` when the radius law has an infinite moment of order `d + s`. -/
theorem lintegral_clusterDiam_rpow_booleanLaw_eq_top (hd : d ≠ 0) (hγ : γ ≠ 0) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν = ∞) :
    ∫⁻ μ, μ.clusterDiam ^ s ∂booleanLaw d γ ν = ∞ := by
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hd)
  exact (isPoissonRandomMeasure_booleanLaw d γ ν).lintegral_clusterDiam_rpow_eq_top hγ hs
    (by simpa using hν)

/-- **Infinite moments of the volume in the Boolean model.** In dimension `d ≥ 1` and at every
positive intensity, the volume of the cluster of the origin has an infinite moment of order `s / d`,
for `s > 0`, when the radius law has an infinite moment of order `d + s`. -/
theorem lintegral_clusterVolume_rpow_booleanLaw_eq_top (hd : d ≠ 0) (hγ : γ ≠ 0) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν = ∞) :
    ∫⁻ μ, μ.clusterVolume ^ (s / d) ∂booleanLaw d γ ν = ∞ := by
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hd)
  simpa using (isPoissonRandomMeasure_booleanLaw d γ ν).lintegral_clusterVolume_rpow_eq_top hγ hs
    (by simpa using hν)

/-- **Infinite moments of the number of balls in the Boolean model.** In dimension `d ≥ 1` and at
every positive intensity, the number of balls centred in the cluster of the origin has an infinite
moment of order `s / d`, for `s > 0`, when the radius law has an infinite moment of order
`d + s`. -/
theorem lintegral_clusterBallCount_rpow_booleanLaw_eq_top (hd : d ≠ 0) (hγ : γ ≠ 0) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν = ∞) :
    ∫⁻ μ, μ.clusterBallCount ^ (s / d) ∂booleanLaw d γ ν = ∞ := by
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hd)
  simpa using (isPoissonRandomMeasure_booleanLaw d γ ν).lintegral_clusterBallCount_rpow_eq_top hγ hs
    (by simpa using hν)

end TauCeti
