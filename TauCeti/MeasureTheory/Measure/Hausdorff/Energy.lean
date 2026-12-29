/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity

/-!
# Energy of a measure and Hausdorff measure

For a measure `μ` on an extended metric space and a real `s`, the `s`-energy of `μ` is
`∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ`, and `x ↦ ∫⁻ y, edist x y ^ (-s) ∂μ` is its potential. The
power is `ENNReal.rpow`, so for `s > 0` the kernel is `∞` on the diagonal. This file relates the
finiteness of energies to the growth of `μ` on balls, and hence to Hausdorff measure and dimension.

* *The energy criterion.* If `s > 0`, the `s`-energy of `μ` is finite and `μ A ≠ 0`, then
  `μH[s] A = ∞`, so `ENNReal.ofReal s ≤ dimH A`. Neither finiteness of `μ` nor measurability of
  `A` is assumed.
  At a point of finite potential, the part of the potential coming from small balls tends to `0`;
  where it is at most `η`, small sets `t` have `μ t ≤ η * ediam t ^ s`, and the mass distribution
  principle bounds `μ` by `η • μH[s]` there. Letting `η` tend to `0` gives the criterion.
* *The converse estimate.* If `μ (closedBall x r) ≤ C * r ^ s` for `0 < r ≤ 1` and `0 ≤ t`, then
  the `t`-potential of `μ` at `x` is at most `μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹`, which is
  finite when `t < s`. Beyond distance `1` the kernel is at most `1`; on `ball x 1` the
  near-pole estimate `TauCeti.setLIntegral_ball_ofReal_dist_rpow_neg_mul_le`, which sums over the
  dyadic shells `2 ^ (-(k + 1)) < dist x y ≤ 2 ^ (-k)`, applies off the null set of points at
  distance `0` from `x`. Frostman's lemma supplies such a finite measure,
  with `C = 1`, on every compact subset of a finite-dimensional real normed space of positive
  `s`-dimensional Hausdorff measure; this estimate turns it into a measure of finite `t`-energy for
  every `0 ≤ t < s`, the converse of the energy criterion for compact sets.

## Main results

* `TauCeti.lowerSemicontinuous_lintegral_edist_rpow_neg`: the potential is lower semicontinuous.
* `TauCeti.hausdorffMeasure_eq_top_of_energy_ne_top`: the energy criterion.
* `TauCeti.le_dimH_of_energy_ne_top`: its consequence `ENNReal.ofReal s ≤ dimH A`.
* `TauCeti.lintegral_edist_rpow_neg_le`: the potential bound from a power bound on small balls;
  `TauCeti.measure_univ_add_mul_two_rpow_mul_inv_ne_top`: this bound is finite for a finite measure
  and `t < s`.
* `TauCeti.lintegral_lintegral_edist_rpow_neg_le` and
  `TauCeti.lintegral_lintegral_edist_rpow_neg_ne_top`: the corresponding bound on the energy, and
  its finiteness for a finite measure and `t < s`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 3.4.2.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X]

/-- The kernel `y ↦ edist x y ^ (-s)` is continuous. -/
private lemma continuous_edist_rpow_neg (x : X) (s : ℝ) : Continuous fun y => edist x y ^ (-s) :=
  ENNReal.continuous_rpow_const.comp (continuous_const.edist continuous_id)

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The `s`-potential `x ↦ ∫⁻ y, edist x y ^ (-s) ∂μ` of any measure is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral_edist_rpow_neg {μ : Measure X} {s : ℝ} :
    LowerSemicontinuous fun x => ∫⁻ y, edist x y ^ (-s) ∂μ := fun _ =>
  lowerSemicontinuousAt_lintegral (fun x => (continuous_edist_rpow_neg x s).measurable.aemeasurable)
    (Eventually.of_forall fun y => by
      simpa only [edist_comm] using
        (continuous_edist_rpow_neg y s).continuousAt.lowerSemicontinuousAt)

end PseudoEMetricSpace

section EMetricSpace

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- If the part of the `s`-potential of `μ` at `x` coming from `closedEBall x ρ` is at
most a finite `η`, then every set `t` containing `x` with `ediam t < ρ` has
`μ t ≤ η * ediam t ^ s`. -/
private lemma measure_le_mul_ediam_rpow_of_setLIntegral_le [OpensMeasurableSpace X] {s : ℝ}
    (hs : 0 < s) {x : X} {ρ η : ℝ≥0∞} (hη : η ≠ ∞)
    (hρ : ∫⁻ y in closedEBall x ρ, edist x y ^ (-s) ∂μ ≤ η) {t : Set X} (hxt : x ∈ t)
    (ht : ediam t < ρ) : μ t ≤ η * ediam t ^ s := by
  set d := ediam t
  have hball : μ t ≤ μ (closedEBall x d) :=
    measure_mono fun y hy => edist_le_ediam_of_mem hy hxt
  -- the kernel is at least `d ^ (-s)` on `closedBall x d`
  have hmass : d ^ (-s) * μ (closedEBall x d) ≤ η := calc
    d ^ (-s) * μ (closedEBall x d) = ∫⁻ _ in closedEBall x d, d ^ (-s) ∂μ :=
      (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in closedEBall x d, edist x y ^ (-s) ∂μ :=
      setLIntegral_mono' isClosed_closedEBall.measurableSet fun y hy =>
        ENNReal.rpow_le_rpow_of_nonpos (by simpa [edist_comm] using hy) (neg_nonpos.2 hs.le)
    _ ≤ ∫⁻ y in closedEBall x ρ, edist x y ^ (-s) ∂μ :=
      lintegral_mono_set (closedEBall_subset_closedEBall ht.le)
    _ ≤ η := hρ
  rcases eq_or_ne d 0 with hd0 | hd0
  · -- a set of diameter `0` carries no mass, since the kernel is `∞` at `x`
    rw [hd0, ENNReal.zero_rpow_of_neg (neg_neg_iff_pos.2 hs), ENNReal.top_mul'] at hmass
    split_ifs at hmass with h0
    · exact hball.trans (by rw [hd0, h0]; exact zero_le)
    · exact absurd (top_le_iff.1 hmass) hη
  · have hdtop : d ≠ ∞ := (ht.trans_le le_top).ne
    rw [ENNReal.rpow_neg, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff (ENNReal.rpow_pos (pos_iff_ne_zero.2 hd0) hdtop).ne'
        (ENNReal.rpow_ne_top_of_nonneg hs.le hdtop)] at hmass
    exact hball.trans hmass

/-- At a point where the `s`-potential of `μ` is finite, `s > 0`, the part of the potential
coming from small closed balls is arbitrarily small. -/
private lemma exists_setLIntegral_closedBall_lt [OpensMeasurableSpace X] {s : ℝ} (hs : 0 < s)
    {x : X} (hx : ∫⁻ y, edist x y ^ (-s) ∂μ ≠ ∞) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ n : ℕ, ∫⁻ y in closedEBall x ((n : ℝ≥0∞) + 1)⁻¹, edist x y ^ (-s) ∂μ < η := by
  set k : X → ℝ≥0∞ := fun y => edist x y ^ (-s)
  have hk : Measurable k := (continuous_edist_rpow_neg x s).measurable
  set f : ℕ → X → ℝ≥0∞ := fun n => (closedEBall x ((n : ℝ≥0∞) + 1)⁻¹).indicator k
  have hf_anti : Antitone f := fun m n hmn =>
    indicator_le_indicator_of_subset (closedEBall_subset_closedEBall
      (ENNReal.inv_le_inv.2 (by gcongr))) (fun _ => zero_le)
  -- the infimum of the truncated kernels is the kernel on `{x}`
  have hf_inf (y : X) : ⨅ n, f n y = ({x} : Set X).indicator k y := by
    rcases eq_or_ne y x with rfl | hyx
    · simp [f]
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (edist_pos.2 hyx).ne'
      rw [indicator_of_notMem (by simpa using hyx)]
      refine le_antisymm (iInf_le_of_le n (indicator_of_notMem ?_ _).le) zero_le
      rw [mem_closedEBall, not_le]
      exact (ENNReal.inv_le_inv.2 le_self_add).trans_lt hn
  -- a point of finite potential is not an atom, the kernel being `∞` there
  have hkx : k x = ∞ := by simp [k, ENNReal.zero_rpow_of_neg (neg_neg_iff_pos.2 hs)]
  have hatom : k x * μ {x} ≠ ∞ := ne_top_of_le_ne_top hx (by
    rw [← lintegral_singleton' hk]
    exact setLIntegral_le_lintegral _ _)
  rw [hkx, ENNReal.top_mul'] at hatom
  have hlim : ⨅ n, ∫⁻ y, f n y ∂μ = 0 := by
    rw [← lintegral_iInf (fun n => hk.indicator isClosed_closedEBall.measurableSet)
      hf_anti (ne_top_of_le_ne_top hx (lintegral_mono (indicator_le_self _ _))),
      lintegral_congr hf_inf, lintegral_indicator (measurableSet_singleton x),
      lintegral_singleton' hk, hkx, ENNReal.top_mul']
    simpa using hatom
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 (hlim.trans_lt hη)
  exact ⟨n, by rwa [← lintegral_indicator isClosed_closedEBall.measurableSet]⟩

variable [BorelSpace X]

/-- **The energy criterion.** If `s > 0`, the measure `μ` has finite `s`-energy and `μ A ≠ 0`,
then `A` has infinite `s`-dimensional Hausdorff measure. Neither finiteness of `μ` nor
measurability of `A` is assumed. -/
theorem hausdorffMeasure_eq_top_of_energy_ne_top {A : Set X} (hA : μ A ≠ 0) {s : ℝ} (hs : 0 < s)
    (h : ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ ≠ ∞) : μH[s] A = ∞ := by
  -- for every finite `η > 0`, `μ A ≤ η * μH[s] A`
  have key (η : ℝ≥0∞) (hη0 : η ≠ 0) (hη : η ≠ ∞) : μ A ≤ η * μH[s] A := by
    set E : ℕ → Set X := fun n =>
      {x | ∫⁻ y in closedEBall x ((n : ℝ≥0∞) + 1)⁻¹, edist x y ^ (-s) ∂μ ≤ η}
    have hE : Monotone E := fun m n hmn x hx => le_trans (lintegral_mono_set
      (closedEBall_subset_closedEBall (ENNReal.inv_le_inv.2 (by gcongr)))) hx
    -- almost every point has finite potential, hence lies in some `E n`
    have hnull : μ (⋃ n, E n)ᶜ = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 (ae_lt_top
        lowerSemicontinuous_lintegral_edist_rpow_neg.measurable h))
      simp only [mem_compl_iff, mem_iUnion, not_exists, E, mem_ofPred_eq, not_le] at hx
      rw [mem_ofPred_eq, lt_top_iff_ne_top, not_not]
      by_contra hxtop
      obtain ⟨n, hn⟩ := exists_setLIntegral_closedBall_lt hs hxtop (pos_iff_ne_zero.2 hη0)
      exact (hx n).not_gt hn
    calc μ A = μ (⋃ n, A ∩ E n) := by rw [← inter_iUnion, measure_inter_conull hnull]
      _ = ⨆ n, μ (A ∩ E n) := (monotone_const.inter hE).measure_iUnion
      _ ≤ η * μH[s] A := iSup_le fun n => by
        refine (Measure.measure_le_mul_hausdorffMeasure_of_le_mul_ediam_rpow μ hη0 hη
          (A := A ∩ E n) fun x hx => ⟨((n : ℝ≥0∞) + 1)⁻¹, by simp, fun t hxt ht =>
            measure_le_mul_ediam_rpow_of_setLIntegral_le hs hη hx.2 hxt ht⟩).trans ?_
        gcongr
        exact inter_subset_left
  by_contra hH
  have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * μH[s] A) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hH)
  refine hA (nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ?_))
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact key _ (by simp) (by simpa using (Nat.one_le_iff_ne_zero.1 hn))

/-- A set charged by a measure of finite `s`-energy, `s > 0`, has Hausdorff dimension at least
`s`. -/
theorem le_dimH_of_energy_ne_top {A : Set X} (hA : μ A ≠ 0) {s : ℝ} (hs : 0 < s)
    (h : ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ ≠ ∞) : ENNReal.ofReal s ≤ dimH A :=
  le_dimH_of_hausdorffMeasure_eq_top (by
    rw [Real.coe_toNNReal _ hs.le]
    exact hausdorffMeasure_eq_top_of_energy_ne_top hA hs h)

end EMetricSpace

/-- The bound of `TauCeti.lintegral_edist_rpow_neg_le` on the `t`-potential is finite for a finite
measure `μ`, if `C ≠ ∞` and `t < s`. -/
theorem measure_univ_add_mul_two_rpow_mul_inv_ne_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {C : ℝ≥0∞} (hC : C ≠ ∞) {s t : ℝ} (hts : t < s) :
    μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹ ≠ ∞ := by
  have hlt : (2 : ℝ≥0∞) ^ (t - s) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg ENNReal.one_lt_two (by linarith)
  have h2 : (2 : ℝ≥0∞) ^ t ≠ ∞ := by simp [ENNReal.rpow_eq_top_iff]
  exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.mul_ne_top (ENNReal.mul_ne_top hC h2)
    (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hlt).ne')⟩

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

/-- If `μ (closedBall x r) ≤ C * r ^ s` for `0 < r ≤ 1`, where `C ≠ ∞` and `0 ≤ t < s`, then the
part of the `t`-potential of `μ` at `x` coming from `ball x 1` is at most
`C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹`. -/
private lemma setLIntegral_ball_edist_rpow_neg_le {x : X} {C : ℝ≥0∞} (hC : C ≠ ∞) {s t : ℝ}
    (ht : 0 ≤ t) (hts : t < s)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    ∫⁻ y in ball x 1, edist x y ^ (-t) ∂μ ≤ C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹ := by
  -- the points at distance `0` from `x` lie in every small ball, so they form a null set
  have hZ : μ {y | dist x y = 0} = 0 := by
    have hlim : Tendsto (fun r : ℝ => C * ENNReal.ofReal r ^ s) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun r : ℝ => ENNReal.ofReal r ^ s :=
        ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
      simpa [ENNReal.zero_rpow_of_pos (ht.trans_lt hts)] using
        ENNReal.Tendsto.const_mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inr hC)
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
    exact (measure_mono (s := {y | dist x y = 0}) fun y (hy : dist x y = 0) => by
      simp [mem_closedBall, dist_comm, hy, hr.1.le]).trans (h r hr.1 hr.2)
  -- off that null set the kernel is `ENNReal.ofReal (dist y x ^ (-t))`
  have hker : ∀ᵐ y ∂μ.restrict (ball x 1),
      edist x y ^ (-t) = ENNReal.ofReal (dist y x ^ (-t)) * 1 :=
    ae_restrict_of_ae (eventually_of_mem (compl_mem_ae_iff.2 hZ) fun y hy => by
      rw [edist_dist, ENNReal.ofReal_rpow_of_pos (dist_nonneg.lt_of_ne' hy), dist_comm, mul_one])
  have h2 (u : ℝ) : ENNReal.ofReal ((2 : ℝ) ^ u) = 2 ^ u := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc ∫⁻ y in ball x 1, edist x y ^ (-t) ∂μ
      = ∫⁻ y in ball x 1, ENNReal.ofReal (dist y x ^ (-t)) * 1 ∂μ := lintegral_congr_ae hker
    _ ≤ C * ENNReal.ofReal (2 ^ t / (1 - 2 ^ (t - s)) * 1 ^ (s - t)) :=
        setLIntegral_ball_ofReal_dist_rpow_neg_mul_le (fun r hr hr1 => by
          rw [setLIntegral_one, ← ENNReal.ofReal_rpow_of_pos hr]
          exact h r hr hr1) ht hts one_pos
    _ = C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹ := by
        have hpos : (0 : ℝ) < 1 - 2 ^ (t - s) :=
          sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
        simp [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ t),
          ENNReal.ofReal_inv_of_pos hpos,
          ENNReal.ofReal_sub _ (by positivity : (0 : ℝ) ≤ 2 ^ (t - s)), h2, mul_assoc]

/-- **Potential bound from a power bound on small balls.** If `t ≥ 0` and
`μ (closedBall x r) ≤ C * r ^ s` for `0 < r ≤ 1`, then the `t`-potential of `μ` at `x` is at most
`μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹`, a finite bound when `μ` is finite, `C ≠ ∞` and
`t < s`. -/
theorem lintegral_edist_rpow_neg_le {x : X} {C : ℝ≥0∞} {s t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    ∫⁻ y, edist x y ^ (-t) ∂μ ≤ μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹ := by
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := 1)), add_comm]
  refine add_le_add ?_ ?_
  · -- beyond distance `1` the kernel is at most `1`
    calc ∫⁻ y in (ball x 1)ᶜ, edist x y ^ (-t) ∂μ ≤ ∫⁻ _ in (ball x 1)ᶜ, 1 ∂μ :=
          setLIntegral_mono' measurableSet_ball.compl fun y hy => by
            refine (ENNReal.rpow_le_rpow_of_nonpos ?_ (neg_nonpos.2 ht)).trans_eq
              (ENNReal.one_rpow _)
            rw [edist_dist]
            exact ENNReal.one_le_ofReal.2 (by simpa [dist_comm] using hy)
      _ ≤ μ univ := by
          rw [setLIntegral_one]
          exact measure_mono (subset_univ _)
  rcases eq_or_ne C 0 with rfl | hC0
  · -- for `C = 0` the unit ball is null
    rw [setLIntegral_measure_zero _ _ (measure_mono_null ball_subset_closedBall
      (nonpos_iff_eq_zero.1 ((h 1 one_pos le_rfl).trans_eq (zero_mul _))))]
    exact zero_le
  rcases lt_or_ge t s with hts | hst
  · rcases eq_or_ne C ∞ with rfl | hC
    · simp [ENNReal.top_mul, (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne']
    · exact setLIntegral_ball_edist_rpow_neg_le hC ht hts h
  · -- for `s ≤ t` the right-hand side is `∞`
    have h1 : (1 : ℝ≥0∞) - 2 ^ (t - s) = 0 := tsub_eq_zero_of_le ((ENNReal.one_rpow _).symm.trans_le
      (ENNReal.rpow_le_rpow one_le_two (sub_nonneg.2 hst)))
    simp [h1, hC0, (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne']

/-- **Energy bound from a power bound on small balls.** If `t ≥ 0` and, at almost every `x`,
`μ (closedBall x r) ≤ C * r ^ s` for `0 < r ≤ 1`, then the `t`-energy of `μ` is at most
`μ univ * (μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹)`. -/
theorem lintegral_lintegral_edist_rpow_neg_le {C : ℝ≥0∞} {s t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    ∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ ≤
      μ univ * (μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹) := by
  rw [mul_comm, ← lintegral_const]
  exact lintegral_mono_ae (h.mono fun x hx => lintegral_edist_rpow_neg_le ht hx)

/-- A finite measure with `μ (closedBall x r) ≤ C * r ^ s` for `0 < r ≤ 1` at almost every `x`,
where `C ≠ ∞`, has finite `t`-energy for every `0 ≤ t < s`. -/
theorem lintegral_lintegral_edist_rpow_neg_ne_top [IsFiniteMeasure μ] {C : ℝ≥0∞} (hC : C ≠ ∞)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t < s)
    (h : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    ∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _)
    (measure_univ_add_mul_two_rpow_mul_inv_ne_top hC hts))
    (lintegral_lintegral_edist_rpow_neg_le ht h)

end PseudoMetricSpace

end TauCeti
