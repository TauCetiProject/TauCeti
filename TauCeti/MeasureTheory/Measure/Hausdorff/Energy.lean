/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Covering.HausdorffDensity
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
  finite when `t < s`. Splitting the points `y` according to which dyadic shell
  `2 ^ (-(k + 1)) < dist x y ≤ 2 ^ (-k)` they lie in, the kernel is at most `2 ^ ((k + 1) t)` on
  the shell and at most `1` beyond distance `1`. Frostman's lemma supplies such a finite measure,
  with `C = 1`, on every compact subset of a finite-dimensional real normed space of positive
  `s`-dimensional Hausdorff measure; this estimate turns it into a measure of finite `t`-energy for
  every `0 ≤ t < s`, the converse of the energy criterion for compact sets.

## Main results

* `TauCeti.lowerSemicontinuous_lintegral_edist_rpow`: the potential is lower semicontinuous.
* `TauCeti.hausdorffMeasure_eq_top_of_energy_ne_top`: the energy criterion.
* `TauCeti.le_dimH_of_energy_ne_top`: its consequence `ENNReal.ofReal s ≤ dimH A`.
* `TauCeti.lintegral_edist_rpow_le`: the potential bound from a power bound on small balls.
* `TauCeti.lintegral_lintegral_edist_rpow_le` and `TauCeti.lintegral_lintegral_edist_rpow_ne_top`:
  the corresponding bound on the energy, and its finiteness for a finite measure and `t < s`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 3.4.2.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The `s`-potential `x ↦ ∫⁻ y, edist x y ^ (-s) ∂μ` of any measure is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral_edist_rpow {μ : Measure X} {s : ℝ} :
    LowerSemicontinuous fun x => ∫⁻ y, edist x y ^ (-s) ∂μ := fun _ =>
  lowerSemicontinuousAt_lintegral
    (fun _ => (ENNReal.continuous_rpow_const.comp
      (continuous_const.edist continuous_id)).measurable.aemeasurable)
    (Eventually.of_forall fun _ => (ENNReal.continuous_rpow_const.comp
      (continuous_id.edist continuous_const)).continuousAt.lowerSemicontinuousAt)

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
  have hk : Measurable k :=
    (ENNReal.continuous_rpow_const.comp (continuous_const.edist continuous_id)).measurable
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
        lowerSemicontinuous_lintegral_edist_rpow.measurable h))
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

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The kernel `edist x y ^ (-t)`, `t ≥ 0`, is at most `1` beyond distance `1`, and at most
`2 ^ ((k + 1) t)` on the dyadic shell `2 ^ (-(k + 1)) < dist x y ≤ 2 ^ (-k)`. -/
private lemma edist_rpow_le_one_add_tsum (x y : X) {t : ℝ} (ht : 0 ≤ t) :
    edist x y ^ (-t) ≤ 1 + ∑' k : ℕ, (closedBall x ((2 : ℝ) ^ (-(k : ℝ)))).indicator
      (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * t))) y := by
  rcases lt_or_ge 1 (dist x y) with h1 | h1
  · -- beyond distance `1`
    refine le_trans ?_ le_self_add
    rw [edist_dist, ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans h1)]
    exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos h1.le (neg_nonpos.2 ht))
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · -- `y` is at distance `0`: it lies in every ball, and the series diverges
    refine le_trans le_top (le_trans ?_ le_add_self)
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
    refine tsum_le_tsum fun k => ?_
    rw [indicator_of_mem (by simp [mem_closedBall, dist_comm, ← h0])]
    exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by norm_num) (by positivity))
  · -- `y` lies on the `k`-th dyadic shell
    obtain ⟨k, hk1, hk⟩ := exists_nat_pow_near_of_lt_one h0 h1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hpow (n : ℕ) : ((1 : ℝ) / 2) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [hpow] at hk1 hk
    refine le_trans ?_ (le_trans (le_tsum _ k) le_add_self)
    rw [indicator_of_mem (by rwa [mem_closedBall, dist_comm]), edist_dist,
      ENNReal.ofReal_rpow_of_pos h0]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos (by positivity) hk1.le
      (neg_nonpos.2 ht)).trans_eq ?_)
    rw [← Real.rpow_mul (by norm_num)]
    push_cast
    ring_nf

/-- The `k`-th term of the dyadic series:
`2 ^ ((k + 1) t) * (2 ^ (-k)) ^ s = 2 ^ t * (2 ^ (t - s)) ^ k`. -/
private lemma ofReal_two_rpow_mul_ofReal_two_rpow (k : ℕ) (s t : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * t)) * ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ))) ^ s =
      2 ^ t * (2 ^ (t - s)) ^ k := by
  have h2 (u : ℝ) : (2 : ℝ≥0∞) ^ u = ENNReal.ofReal ((2 : ℝ) ^ u) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h2, h2, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  ring_nf

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

/-- **Potential bound from a power bound on small balls.** If `t ≥ 0` and
`μ (closedBall x r) ≤ C * r ^ s` for `0 < r ≤ 1`, then the `t`-potential of `μ` at `x` is at most
`μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹`, a finite bound when `μ` is finite, `C ≠ ∞` and
`t < s`. -/
theorem lintegral_edist_rpow_le {x : X} {C : ℝ≥0∞} {s t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    ∫⁻ y, edist x y ^ (-t) ∂μ ≤ μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹ := calc
  ∫⁻ y, edist x y ^ (-t) ∂μ
    ≤ ∫⁻ y, (1 + ∑' k : ℕ, (closedBall x ((2 : ℝ) ^ (-(k : ℝ)))).indicator
        (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * t))) y) ∂μ :=
      lintegral_mono fun y => edist_rpow_le_one_add_tsum x y ht
  _ = μ univ + ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * t)) *
        μ (closedBall x ((2 : ℝ) ^ (-(k : ℝ)))) := by
      rw [lintegral_add_left measurable_const, lintegral_one, lintegral_tsum fun k =>
        (measurable_const.indicator measurableSet_closedBall).aemeasurable]
      simp_rw [lintegral_indicator_const measurableSet_closedBall]
  _ ≤ μ univ + ∑' k : ℕ, C * 2 ^ t * (2 ^ (t - s)) ^ k := by
      refine add_le_add_right (tsum_le_tsum fun k => ?_) _
      calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * t)) *
            (C * ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ))) ^ s) := by
            gcongr
            exact h _ (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp))
        _ = C * 2 ^ t * (2 ^ (t - s)) ^ k := by
            rw [mul_left_comm, ofReal_two_rpow_mul_ofReal_two_rpow, mul_assoc]
  _ = μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- **Energy bound from a power bound on small balls.** If `t ≥ 0` and, at almost every `x`,
`μ (closedBall x r) ≤ C * r ^ s` for `0 < r ≤ 1`, then the `t`-energy of `μ` is at most
`μ univ * (μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹)`. -/
theorem lintegral_lintegral_edist_rpow_le {C : ℝ≥0∞} {s t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    ∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ ≤
      μ univ * (μ univ + C * 2 ^ t * (1 - 2 ^ (t - s))⁻¹) := by
  rw [mul_comm, ← lintegral_const]
  exact lintegral_mono_ae (h.mono fun x hx => lintegral_edist_rpow_le ht hx)

/-- A finite measure with `μ (closedBall x r) ≤ C * r ^ s` for `0 < r ≤ 1` at almost every `x`,
where `C ≠ ∞`, has finite `t`-energy for every `0 ≤ t < s`. -/
theorem lintegral_lintegral_edist_rpow_ne_top [IsFiniteMeasure μ] {C : ℝ≥0∞} (hC : C ≠ ∞)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t < s)
    (h : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    ∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_lintegral_edist_rpow_le ht h)
  have hlt : (2 : ℝ≥0∞) ^ (t - s) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg ENNReal.one_lt_two (by linarith)
  have h2 : (2 : ℝ≥0∞) ^ t ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ht ENNReal.ofNat_ne_top
  exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC h2)
      (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hlt).ne')⟩)

end PseudoMetricSpace

end TauCeti
