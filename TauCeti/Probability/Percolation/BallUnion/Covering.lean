/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Inequality
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Covering by the Poisson Boolean model with random radii

Let `E` be a real normed space of finite dimension `d ≥ 1` with an additive Haar measure `m`, and
let `ν` be a measure on `ℝ`. The Poisson Boolean model of intensity `γ` and radius law `ν` is the
union of the open balls `ball c r` over the points `(c, r)` of a Poisson random measure on `E × ℝ`
with intensity `γ • m.prod ν`. This file computes the probability that a single ball of the model
contains a given ball, and proves the **covering dichotomy**: the model covers `E` almost surely
when `γ > 0` and the moment `∫ ρ ^ d ν(dρ)` is infinite, and almost surely does not cover `E`
otherwise.

In the first case already a single ball contains `ball 0 n`, for every `n`. For the second case,
which needs no zero-one law, take a sequence of points `xₖ` and radii `Rₖ` such that the balls
`ball xₖ Rₖ` are disjoint. The balls of radius less than `Rₖ` which contain `xₖ` are centred in
`ball xₖ Rₖ`, so the point process has infinitely many independent chances, of probabilities
bounded below, to leave some `xₖ` uncovered by them. The remaining balls, those of radius at least
`Rₖ` which contain `xₖ`, have a small total mean number when the `Rₖ` grow fast.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.measure_ball_subset_ball_ne_zero`: the probability
  that one ball of the model contains `ball x r`;
  `TauCeti.Probability.IsPoissonRandomMeasure.one_sub_expNeg_le_measure_ball_subset_ball_ne_zero`:
  its lower bound by the tail moment of the radius.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_lt_radius_ne_zero`: the probability that some
  ball of radius `ρ > a` contains `x` within half its radius.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_ballUnion_eq_univ`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_ballUnion_ne_univ`: the two cases of the dichotomy.
* `TauCeti.booleanLaw_setOf_ballUnion_eq_univ`: the dichotomy for the model on `ℝ^d`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Lemma 3.9 and the display (12) in its proof.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: the balls containing a point within half their radius, in the
  proof of Lemma 10.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 16.4: the covering of the whole space.
-/

public section

open Filter MeasureTheory Measure Metric Module ProbabilityTheory Set

open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- The mean number of balls with radius `ρ` in `s` and centre in a set `t ρ`. -/
private theorem smul_prod_apply_setOf {E : Type*} [MeasurableSpace E] {m : Measure E}
    [SFinite m] {γ : ℝ≥0} {ν : Measure ℝ} [SFinite ν] {t : ℝ → Set E} {s : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet {p : E × ℝ | p.1 ∈ t p.2}) :
    (γ • m.prod ν) {p : E × ℝ | p.2 ∈ s ∧ p.1 ∈ t p.2} = γ * ∫⁻ ρ in s, m (t ρ) ∂ν := by
  have hA : MeasurableSet {p : E × ℝ | p.2 ∈ s ∧ p.1 ∈ t p.2} := (measurable_snd hs).inter ht
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, prod_apply_symm hA, ← lintegral_indicator hs]
  congr 2
  funext ρ
  by_cases hρ : ρ ∈ s <;> simp [hρ, preimage, ofPred_and]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ} [SigmaFinite ν] {N : Ω → Measure (E × ℝ)}

/-! ### One ball containing a given ball -/

/-- The balls of radius in `s` that contain `x` within the fraction `t` of their radius have mean
number `γ m(B(0, t)) ∫_s ρ ^ d ν(dρ)`. -/
private theorem smul_prod_apply_setOf_dist_lt [Nontrivial E] (x : E) {t : ℝ} (ht : 0 ≤ t)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (γ • m.prod ν) {p : E × ℝ | p.2 ∈ s ∧ dist x p.1 < p.2 * t} =
      γ * (m (ball 0 t) * ∫⁻ ρ in s, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) := by
  have h := smul_prod_apply_setOf (m := m) (γ := γ) (ν := ν) (t := fun ρ ↦ ball x (ρ * t)) hs
    (measurableSet_lt (measurable_fst.dist measurable_const) (measurable_snd.mul_const t))
  simp only [mem_ball'] at h
  rw [h, ← lintegral_const_mul' _ _ measure_ball_lt_top.ne]
  congr 2
  funext ρ
  rcases le_or_gt 0 ρ with hρ | hρ
  · rw [addHaar_ball_mul m x hρ, ENNReal.ofReal_pow hρ, mul_comm]
  · rw [ball_eq_empty.2 (mul_nonpos_of_nonpos_of_nonneg hρ.le ht), measure_empty,
      ENNReal.ofReal_of_nonpos hρ.le, zero_pow finrank_pos.ne', mul_zero]

/-- The balls which contain `ball x r` form a closed set of centres and radii. -/
private theorem measurableSet_setOf_ball_subset_ball [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r) :
    MeasurableSet {p : E × ℝ | ball x r ⊆ ball p.1 p.2} := by
  simp only [ball_subset_ball_iff hr]
  exact measurableSet_le ((measurable_const.dist measurable_fst).const_add r) measurable_snd

/-- **One ball containing a ball.** In a Poisson Boolean model on a space of dimension at least
`1`, some ball contains `ball x r` with probability
`1 - exp (-γ ∫ m(closedBall 0 (ρ - r)) ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_ball_subset_ball_ne_zero [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) {r : ℝ} (hr : 0 < r) :
    P {ω | N ω {p | ball x r ⊆ ball p.1 p.2} ≠ 0} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ, m (closedBall 0 (ρ - r)) ∂ν) := by
  rw [h.measure_apply_ne_zero_eq_one_sub_expNeg (measurableSet_setOf_ball_subset_ball x hr)]
  have hm : MeasurableSet {p : E × ℝ | p.1 ∈ closedBall x (p.2 - r)} :=
    measurableSet_le (measurable_fst.dist measurable_const) (measurable_snd.sub_const r)
  have hint := smul_prod_apply_setOf (m := m) (γ := γ) (ν := ν)
    (t := fun ρ ↦ closedBall x (ρ - r)) .univ hm
  simp only [mem_univ, true_and, Measure.restrict_univ, addHaar_closedBall_center m x] at hint
  rw [← hint]
  congr 4 with p
  rw [mem_ofPred_eq, mem_ofPred_eq, ball_subset_ball_iff hr, mem_closedBall', le_sub_iff_add_le']

/-- In a Poisson Boolean model on a space of dimension `d ≥ 1`, some ball contains `ball x r` with
probability at least `1 - exp (-γ 2⁻ᵈ m(B(0, 1)) ∫_{[2r, ∞)} ρ ^ d ν(dρ))`: every ball of radius
`ρ ≥ 2 * r` whose centre has distance less than `ρ / 2` from `x` contains it. -/
theorem IsPoissonRandomMeasure.one_sub_expNeg_le_measure_ball_subset_ball_ne_zero [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) (r : ℝ) :
    1 - ENNReal.expNeg (γ * (2⁻¹ ^ finrank ℝ E * m (ball 0 1) *
        ν.radiusTail (finrank ℝ E) (2 * r))) ≤
      P {ω | N ω {p | ball x r ⊆ ball p.1 p.2} ≠ 0} := by
  have hball : m (ball (0 : E) 2⁻¹) = 2⁻¹ ^ finrank ℝ E * m (ball 0 1) := by
    rw [addHaar_ball m 0 (by norm_num), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [← hball, radiusTail_def,
    ← smul_prod_apply_setOf_dist_lt x (by norm_num) measurableSet_Ici,
    ← h.measure_apply_ne_zero_eq_one_sub_expNeg]
  · refine measure_mono fun ω hω h0 ↦ hω (measure_mono_null (fun p hp ↦ ?_) h0)
    obtain ⟨h1, h2⟩ := hp
    rw [mem_Ici] at h1
    exact ball_subset_ball' (by linarith)
  · exact (measurable_snd measurableSet_Ici).inter
      (measurableSet_lt (measurable_const.dist measurable_fst) (measurable_snd.mul_const _))

/-- In a Poisson Boolean model, some ball of radius `ρ > a` whose centre has distance less than
`ρ / 2` from `x` exists with probability `1 - exp (-γ ∫_{(a, ∞)} m(B(0, ρ / 2)) ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_lt_radius_ne_zero
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) (a : ℝ) :
    P {ω | N ω {p | a < p.2 ∧ dist x p.1 < p.2 / 2} ≠ 0} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ in Ioi a, m (ball 0 (ρ / 2)) ∂ν) := by
  have hm : MeasurableSet {p : E × ℝ | p.1 ∈ ball x (p.2 / 2)} :=
    measurableSet_lt (measurable_fst.dist measurable_const) (measurable_snd.div_const 2)
  have hint := smul_prod_apply_setOf (m := m) (γ := γ) (ν := ν) (t := fun ρ ↦ ball x (ρ / 2))
    (measurableSet_Ioi (a := a)) hm
  simp only [mem_ball', mem_Ioi, addHaar_ball_center m x] at hint hm
  rw [← hint, h.measure_apply_ne_zero_eq_one_sub_expNeg]
  exact (measurableSet_lt measurable_const measurable_snd).inter hm

/-! ### The covering dichotomy -/

/-- **Covering when the moment is infinite.** If `ν` is finite, `γ ≠ 0` and `∫ ρ ^ d ν(dρ) = ∞` in
dimension `d ≥ 1`, then the balls of the Poisson Boolean model cover the space almost surely. -/
theorem IsPoissonRandomMeasure.ae_ballUnion_eq_univ [Nontrivial E] [IsFiniteMeasure ν]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hγ : γ ≠ 0)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν = ∞) : ∀ᵐ ω ∂P, (N ω).ballUnion = univ := by
  have := h.isProbabilityMeasure
  -- Balls of bounded radius contribute a finite amount to the moment.
  have htail (R : ℝ) : ν.radiusTail (finrank ℝ E) R = ∞ := by
    have hlt : ∫⁻ ρ in Iio R, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν < ∞ :=
      setLIntegral_lt_top_of_le_nnreal (measure_ne_top _ _)
        ⟨R.toNNReal ^ finrank ℝ E, fun ρ hρ ↦ by
          rw [ENNReal.coe_pow]
          exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (le_of_lt hρ)) _⟩
    rw [← lintegral_add_compl _ (measurableSet_Iio (a := R)), compl_Iio, ← radiusTail_def,
      ENNReal.add_eq_top] at hν
    exact hν.resolve_left hlt.ne
  have hball (n : ℕ) : ∀ᵐ ω ∂P, N ω {p | ball (0 : E) (n + 1) ⊆ ball p.1 p.2} ≠ 0 := by
    have hle := h.one_sub_expNeg_le_measure_ball_subset_ball_ne_zero 0 ((n : ℝ) + 1)
    have hm := measurableSet_setOf_ball_subset_ball (0 : E) (r := (n : ℝ) + 1) (by positivity)
    rw [htail, ENNReal.mul_top (mul_ne_zero (by simp) (measure_ball_pos m 0 one_pos).ne'),
      ENNReal.mul_top (by simpa using hγ), ENNReal.expNeg_top, ENNReal.coe_zero, tsub_zero] at hle
    refine (mem_ae_iff_prob_eq_one ?_).2 (le_antisymm prob_le_one hle)
    exact ((measurable_coe hm).comp h.measurable) (measurableSet_singleton 0).compl
  filter_upwards [ae_all_iff.2 hball] with ω hω
  refine eq_univ_of_forall fun y ↦ mem_ballUnion_iff.2 fun h0 ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  exact hω n (measure_mono_null (fun p hp ↦ hp (mem_ball_zero_iff.2 (by linarith))) h0)

/-- In a nontrivial real normed space there are points at pairwise distances at least
`R i + R j`, for every sequence of radii `R i ≥ 0`. -/
private theorem exists_forall_add_le_dist (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n) :
    ∃ x : ℕ → E, Pairwise fun i j ↦ R i + R j ≤ dist (x i) (x j) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  -- Put consecutive tangent balls of radii `R i` along a line.
  let t (n : ℕ) : ℝ := 2 * ∑ i ∈ Finset.range (n + 1), R i - R n
  have ht {i j : ℕ} (hij : i < j) : R i + R j ≤ t j - t i := by
    have : ∑ k ∈ Finset.range (i + 1), R k ≤ ∑ k ∈ Finset.range j, R k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hij) fun k _ _ ↦ hR k
    simp only [t, Finset.sum_range_succ _ j]
    linarith
  have hdist (i j : ℕ) : dist (t i • v) (t j • v) = |t j - t i| := by
    rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
  refine ⟨fun n ↦ t n • v, fun i j hij ↦ ?_⟩
  beta_reduce
  rw [hdist]
  rcases hij.lt_or_gt with hij | hij
  · exact (ht hij).trans (le_abs_self _)
  · rw [abs_sub_comm, add_comm]
    exact (ht hij).trans (le_abs_self _)

/-- When the moment is finite, every multiple of the tail moment is small at a large threshold. -/
private theorem exists_nonneg_mul_radiusTail_le {ν : Measure ℝ} {d : ℕ}
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≠ ∞) {C δ : ℝ≥0∞} (hC : C ≠ ∞) (hδ : δ ≠ 0) :
    ∃ R : ℝ, 0 ≤ R ∧ C * ν.radiusTail d R ≤ δ := by
  have ht := ENNReal.Tendsto.const_mul (tendsto_radiusTail_atTop hν) (.inr hC)
  rw [mul_zero] at ht
  exact ((eventually_ge_atTop 0).and (ht.eventually_le_const (pos_iff_ne_zero.2 hδ))).exists

/-- **No covering when the moment is finite.** If `∫ ρ ^ d ν(dρ) < ∞` in dimension `d ≥ 1`, then
the balls of the Poisson Boolean model almost surely do not cover the space. -/
theorem IsPoissonRandomMeasure.ae_ballUnion_ne_univ [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν))
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν ≠ ∞) : ∀ᵐ ω ∂P, (N ω).ballUnion ≠ univ := by
  have hB : m (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hmeas (x : E) : MeasurableSet {p : E × ℝ | dist x p.1 < p.2 * 1} :=
    measurableSet_lt (measurable_const.dist measurable_fst) (measurable_snd.mul_const 1)
  simp only [ae_iff, not_not]
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.2 hε).ne' ℕ
  -- Choose the radii so that the balls of radius at least `R n` containing a given point have mean
  -- number at most `δ n`, and points far enough apart.
  choose R hR0 hRδ using fun n ↦ exists_nonneg_mul_radiusTail_le (d := finrank ℝ E) hν
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := γ)) hB) (hδ n).ne'
  obtain ⟨x, hx⟩ := exists_forall_add_le_dist E hR0
  let A (n : ℕ) : Set (E × ℝ) := {p | p.2 ∈ Iio (R n) ∧ dist (x n) p.1 < p.2 * 1}
  let B (n : ℕ) : Set (E × ℝ) := {p | p.2 ∈ Ici (R n) ∧ dist (x n) p.1 < p.2 * 1}
  have hAd : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦
    Set.disjoint_left.2 fun p hi hj ↦ by
      have := hx hij
      have := dist_triangle_right (x i) (x j) p.1
      linarith [hi.1.out, hi.2, hj.1.out, hj.2]
  -- Almost surely some `x n` lies in no ball of radius less than `R n`.
  have hA : ∀ᵐ ω ∂P, ∃ n, N ω (A n) = 0 := by
    refine h.ae_exists_eq_zero (fun n ↦ (measurable_snd measurableSet_Iio).inter (hmeas _)) hAd
      (a := γ * (m (ball (0 : E) 1) * ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν))
      (by finiteness) fun n ↦ ?_
    rw [smul_prod_apply_setOf_dist_lt _ zero_le_one measurableSet_Iio]
    gcongr
    exact Measure.restrict_le_self
  calc P {ω | (N ω).ballUnion = univ}
      ≤ P ({ω | ¬ ∃ n, N ω (A n) = 0} ∪ ⋃ n, {ω | N ω (B n) ≠ 0}) := by
        refine measure_mono fun ω hω ↦ or_iff_not_imp_left.2 fun hω' ↦ ?_
        obtain ⟨n, hn⟩ := not_not.1 hω'
        have hxn : x n ∈ (N ω).ballUnion := hω.symm ▸ mem_univ _
        refine mem_iUnion.2 ⟨n, fun hBn ↦ mem_ballUnion_iff.1 hxn ?_⟩
        refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hn hBn)
        rw [mem_ofPred_eq, ← mul_one p.2] at hp
        exact (lt_or_ge p.2 (R n)).imp (⟨·, hp⟩) (⟨·, hp⟩)
    _ ≤ 0 + ∑' n, δ n := by
        refine (measure_union_le _ _).trans (add_le_add (ae_iff.1 hA).le ?_)
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ ?_)
        refine (h.measure_apply_ne_zero_le _).trans ?_
        rw [smul_prod_apply_setOf_dist_lt _ zero_le_one measurableSet_Ici, ← radiusTail_def,
          ← mul_assoc]
        exact hRδ n
    _ ≤ 0 + ε := by gcongr

end TauCeti.Probability

namespace TauCeti

/-- **The covering dichotomy** for the Poisson Boolean model on `ℝ^d`, `d ≥ 1`: the balls cover the
space with probability `1` if `γ > 0` and `∫ ρ ^ d ν(dρ) = ∞`, and with probability `0`
otherwise. -/
theorem booleanLaw_setOf_ballUnion_eq_univ {d : ℕ} (hd : d ≠ 0) (γ : ℝ≥0) (ν : Measure ℝ)
    [IsFiniteMeasure ν] :
    booleanLaw d γ ν {μ | μ.ballUnion = univ} =
      if 0 < γ ∧ ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν = ∞ then 1 else 0 := by
  have := NeZero.mk hd
  have hN := isPoissonRandomMeasure_booleanLaw d γ ν
  split_ifs with h
  · refine (mem_ae_iff_prob_eq_one measurableSet_setOf_ballUnion_eq_univ).1 ?_
    exact hN.ae_ballUnion_eq_univ h.1.ne' (by simpa using h.2)
  · rcases eq_or_ne γ 0 with rfl | hγ
    · rw [booleanLaw_zero, dirac_apply' _ measurableSet_setOf_ballUnion_eq_univ]
      simp [empty_ne_univ]
    · have := hN.ae_ballUnion_ne_univ
        (by simpa using fun h' ↦ h ⟨pos_iff_ne_zero.2 hγ, h'⟩)
      simpa only [id, ae_iff, not_not] using this

end TauCeti
