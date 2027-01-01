/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.RadiusTail
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Ball.SeparatedFamily
import TauCeti.MeasureTheory.Constructions.BorelSpace.BallInclusion
import TauCeti.MeasureTheory.Measure.Haar.Prod.Ball
import TauCeti.MeasureTheory.Measure.Prod.SectionMass
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Covering by the Poisson Boolean model with random radii

Let `E` be a real normed space of finite dimension `d ≥ 1` with an additive Haar measure `m`, and
let `ν` be a finite measure on `ℝ`. The Poisson Boolean model of intensity `γ` and radius law `ν`
is the union of the open balls `ball c r` over the points `(c, r)` of a Poisson random measure on
`E × ℝ` with intensity `γ • m.prod ν`. This file computes the probability that a single ball of the
model contains a given ball, and proves the **covering dichotomy**: the model covers `E` almost
surely when `γ > 0` and the moment `∫ ρ ^ d ν(dρ)` is infinite, and almost surely does not cover `E`
otherwise.

In the first case already a single ball contains `ball 0 n`, for every `n`. For the second case,
which needs no zero-one law, take a sequence of points `xₖ` and radii `Rₖ` such that the balls
`ball xₖ Rₖ` are disjoint. The balls of radius less than `Rₖ` which contain `xₖ` are centred in
`ball xₖ Rₖ`, so the point process has infinitely many independent chances, of probabilities
bounded below, to leave some `xₖ` uncovered by them. The remaining balls, those of radius at least
`Rₖ` which contain `xₖ`, have a small total mean number when the `Rₖ` grow fast.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.measure_ball_subset_ball_ne_zero_eq_one_sub_expNeg`:
  the probability that one ball of the model contains `ball x r`;
  `TauCeti.Probability.IsPoissonRandomMeasure.one_sub_expNeg_le_measure_ball_subset_ball_ne_zero`:
  its lower bound by the tail moment of the radius.
* `IsPoissonRandomMeasure.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg`: the probability
  that some ball of radius `ρ ∈ s` contains `x` within a given fraction of its radius;
  `IsPoissonRandomMeasure.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg_of_nontrivial`:
  the same probability in terms of a moment of the radius, in positive dimension.
* `IsPoissonRandomMeasure.measure_mem_ballUnion_eq_one_sub_expNeg`,
  `IsPoissonRandomMeasure.measure_mem_ballUnion_eq_one_sub_expNeg_of_nontrivial`: the probability
  that the model covers a given point.
* `IsPoissonRandomMeasure.measure_lt_radius_and_dist_lt_ne_zero_eq_one_sub_expNeg`:
  the probability that some ball of radius `ρ > a` contains `x` within half its radius.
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

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ} [SFinite ν] {N : Ω → Measure (E × ℝ)}

/-! ### One ball containing a given ball -/

/-- **One ball containing a ball.** In a Poisson Boolean model on a space of dimension at least
`1`, some ball contains `ball x r` with probability
`1 - exp (-γ ∫ m(closedBall 0 (ρ - r)) ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_ball_subset_ball_ne_zero_eq_one_sub_expNeg [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) {r : ℝ} (hr : 0 < r) :
    P {ω | N ω {p | ball x r ⊆ ball p.1 p.2} ≠ 0} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ, m (closedBall 0 (ρ - r)) ∂ν) := by
  have hset : {p : E × ℝ | ball x r ⊆ ball p.1 p.2} =
      {p | p.1 ∈ closedBall x (p.2 - r)} := by
    ext p
    simp only [mem_ofPred_eq, ball_subset_ball_iff hr, mem_closedBall', le_sub_iff_add_le']
  have hm : MeasurableSet {p : E × ℝ | p.1 ∈ closedBall x (p.2 - r)} :=
    measurableSet_le (measurable_fst.dist measurable_const) (measurable_snd.sub_const r)
  have hint := prod_apply_setOf_mem_and_mem (μ := m) (ν := ν) univ
    (t := fun ρ ↦ closedBall x (ρ - r)) hm
  simp only [mem_univ, true_and, Measure.restrict_univ, addHaar_closedBall_center m x] at hint
  rw [h.measure_apply_ne_zero_eq_one_sub_expNeg (measurableSet_setOf_ball_subset_ball x r),
    Measure.coe_nnreal_smul_apply, hset, hint]

/-- **One ball containing a point well inside.** In a Poisson Boolean model, some ball of radius
`ρ ∈ s` whose centre has distance less than `ρ * t` from `x` exists with probability
`1 - exp (-γ ∫_s m(B(0, ρ t)) ν(dρ))`, for every measurable set `s` and every real `t`. -/
theorem IsPoissonRandomMeasure.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) {s : Set ℝ} (hs : MeasurableSet s)
    (t : ℝ) :
    P {ω | N ω {p | p.2 ∈ s ∧ dist x p.1 < p.2 * t} ≠ 0} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ in s, m (ball 0 (ρ * t)) ∂ν) := by
  have hA : MeasurableSet {p : E × ℝ | p.2 ∈ s ∧ dist x p.1 < p.2 * t} :=
    (measurable_snd hs).inter
      (measurableSet_lt (measurable_const.dist measurable_fst) (measurable_snd.mul_const _))
  rw [h.measure_apply_ne_zero_eq_one_sub_expNeg hA, Measure.coe_nnreal_smul_apply,
    prod_apply_setOf_mem_and_dist_lt_mul_eq_lintegral]

/-- In a Poisson Boolean model on a space of dimension `d ≥ 1`, for measurable `s` and `t ≥ 0`, some
ball of radius `ρ ∈ s` whose centre has distance less than `ρ * t` from `x` exists with probability
`1 - exp (-γ m(B(0, t)) ∫_s (max ρ 0) ^ d ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg_of_nontrivial
    [Nontrivial E] (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) {s : Set ℝ}
    (hs : MeasurableSet s) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | N ω {p | p.2 ∈ s ∧ dist x p.1 < p.2 * t} ≠ 0} =
      1 - ENNReal.expNeg (γ * (m (ball 0 t) * ∫⁻ ρ in s, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν)) := by
  rw [h.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg x hs t,
    ← prod_apply_setOf_mem_and_dist_lt_mul_eq_lintegral m ν s x t,
    prod_apply_setOf_mem_and_dist_lt_mul_of_nontrivial m ν s x ht]

/-- **The probability that a point is covered.** The balls of a Poisson Boolean model cover the
point `x` with probability `1 - exp (-γ ∫ m(B(0, ρ)) ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_mem_ballUnion_eq_one_sub_expNeg
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) :
    P {ω | x ∈ (N ω).ballUnion} = 1 - ENNReal.expNeg (γ * ∫⁻ ρ, m (ball 0 ρ) ∂ν) := by
  simpa [mem_ballUnion_iff] using
    h.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg x MeasurableSet.univ 1

/-- In dimension `d ≥ 1` the balls of a Poisson Boolean model cover the point `x` with probability
`1 - exp (-γ m(B(0, 1)) ∫ (max ρ 0) ^ d ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_mem_ballUnion_eq_one_sub_expNeg_of_nontrivial [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) :
    P {ω | x ∈ (N ω).ballUnion} =
      1 - ENNReal.expNeg (γ * (m (ball 0 1) * ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν)) := by
  simpa [mem_ballUnion_iff] using
    h.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg_of_nontrivial x MeasurableSet.univ
      zero_le_one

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
  rw [radiusTail_def, ← hball,
    ← h.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg_of_nontrivial x measurableSet_Ici
      (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  refine measure_mono fun ω hω h0 ↦ hω (measure_mono_null (fun p hp ↦ ?_) h0)
  rw [mem_ofPred_eq, mem_Ici] at hp
  exact ball_subset_ball' (by linarith [hp.1, hp.2])

/-- In a Poisson Boolean model, some ball of radius `ρ > a` whose centre has distance less than
`ρ / 2` from `x` exists with probability `1 - exp (-γ ∫_{(a, ∞)} m(B(0, ρ / 2)) ν(dρ))`. -/
theorem IsPoissonRandomMeasure.measure_lt_radius_and_dist_lt_ne_zero_eq_one_sub_expNeg
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) (a : ℝ) :
    P {ω | N ω {p | a < p.2 ∧ dist x p.1 < p.2 / 2} ≠ 0} =
      1 - ENNReal.expNeg (γ * ∫⁻ ρ in Ioi a, m (ball 0 (ρ / 2)) ∂ν) := by
  simpa only [mem_Ioi, div_eq_mul_inv] using
    h.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg x measurableSet_Ioi 2⁻¹

/-! ### The covering dichotomy -/

omit [SFinite ν] in
/-- **Covering when the moment is infinite.** If `ν` is finite, `γ ≠ 0` and `∫ ρ ^ d ν(dρ) = ∞`,
where `d` is the dimension, then the balls of the Poisson Boolean model cover the space almost
surely. Under these assumptions `d ≥ 1`. -/
theorem IsPoissonRandomMeasure.ae_ballUnion_eq_univ [IsFiniteMeasure ν]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hγ : γ ≠ 0)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν = ∞) : ∀ᵐ ω ∂P, (N ω).ballUnion = univ := by
  have := h.isProbabilityMeasure
  have : Nontrivial E := by
    by_contra hE
    rw [not_nontrivial_iff_subsingleton] at hE
    simp [finrank_zero_of_subsingleton] at hν
  have hball (n : ℕ) : ∀ᵐ ω ∂P, N ω {p | ball (0 : E) (n + 1) ⊆ ball p.1 p.2} ≠ 0 := by
    have hle := h.one_sub_expNeg_le_measure_ball_subset_ball_ne_zero 0 ((n : ℝ) + 1)
    have hm := measurableSet_setOf_ball_subset_ball (0 : E) ((n : ℝ) + 1)
    rw [radiusTail_eq_top hν,
      ENNReal.mul_top (mul_ne_zero (by simp) (measure_ball_pos m 0 one_pos).ne'),
      ENNReal.mul_top (by simpa using hγ), ENNReal.expNeg_top, ENNReal.coe_zero, tsub_zero] at hle
    refine (mem_ae_iff_prob_eq_one ?_).2 (le_antisymm prob_le_one hle)
    exact ((measurable_coe hm).comp h.measurable) (measurableSet_singleton 0).compl
  filter_upwards [ae_all_iff.2 hball] with ω hω
  refine eq_univ_of_forall fun y ↦ mem_ballUnion_iff.2 fun h0 ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  exact hω n (measure_mono_null (fun p hp ↦ hp (mem_ball_zero_iff.2 (by linarith))) h0)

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
  choose R hRδ using fun n ↦ exists_mul_radiusTail_le (d := finrank ℝ E) hν
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := γ)) hB) (hδ n).ne'
  obtain ⟨x, hx⟩ := exists_pairwise_add_le_dist E R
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
    rw [Measure.coe_nnreal_smul_apply,
      prod_apply_setOf_mem_and_dist_lt_mul_of_nontrivial m ν (Iio (R n)) _ zero_le_one]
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
        rw [Measure.coe_nnreal_smul_apply,
          prod_apply_setOf_mem_and_dist_lt_mul_of_nontrivial m ν (Ici (R n)) _ zero_le_one]
        simpa only [mul_assoc, radiusTail_def] using hRδ n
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
