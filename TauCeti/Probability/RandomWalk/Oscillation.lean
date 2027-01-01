/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.CenteredFiniteVariance
public import TauCeti.Probability.RandomWalk.Killed
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Centered random walks oscillate

A real random walk whose increments are centered with finite positive variance is almost surely
unbounded above and unbounded below. In particular it almost surely enters each half-line
`(-∞, a)` and `(a, ∞)`, so that its ladder epochs in both directions are finite.

By the central limit theorem, the probability that the walk exceeds a level `M` at some time is
bounded below by a positive constant which does not depend on `M`. Hence the walk is unbounded
above with positive probability. Dropping the first increment translates the later positions by a
constant, so this event is invariant under the shift of the increments, which is ergodic, and the
event has probability one. Reflecting the walk gives the statement below.

## Main results

* `MeasureTheory.Measure.CenteredFiniteVariance.ae_not_bddAbove_range_position`,
  `MeasureTheory.Measure.CenteredFiniteVariance.ae_not_bddBelow_range_position`: the walk is almost
  surely unbounded above and below.
* `MeasureTheory.Measure.CenteredFiniteVariance.ae_exists_position_mem_allowed`: the walk started
  at zero almost surely enters the half-line `allowed strict` at a positive time.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, second
  edition, Wiley, 1971, Chapter XII (oscillating random walks).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability TauCeti.Probability.RandomWalk
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure.CenteredFiniteVariance

variable {μ : Measure ℝ}

/-- By the central limit theorem, the walk exceeds every level with probability bounded below by a
constant that does not depend on the level. -/
private theorem exists_pos_forall_le_measure_exists_lt_position [IsProbabilityMeasure μ]
    (h : μ.CenteredFiniteVariance) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ M : ℕ,
      c ≤ infinitePi (fun _ : ℕ ↦ μ) {w | ∃ n, (M : ℝ) < position 0 n w} := by
  set P := infinitePi fun _ : ℕ ↦ μ
  have hlaw : HasLaw (fun w : ℕ → ℝ ↦ w 0) μ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).hasLaw
  have hmean : ∫ w, w 0 ∂P = 0 := hlaw.integral_eq.trans h.integral_eq_zero
  have hL2 : MemLp (fun w : ℕ → ℝ ↦ w 0) 2 P := hlaw.memLp h.memLp
  have hvar : 0 < Var[fun w : ℕ → ℝ ↦ w 0; P] := by
    rw [variance_of_integral_eq_zero hlaw.aemeasurable hmean]
    refine h.integral_sq_pos.trans_eq ?_
    exact (hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).symm
  set v := (Var[fun w : ℕ → ℝ ↦ w 0; P]).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 hvar).ne'
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P) (P' := gaussianReal 0 v)
    (Y := id) (X := fun i (w : ℕ → ℝ) ↦ w i) HasLaw.id hL2
    (iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ) fun i ↦ identDistrib_eval_infinitePi μ i 0)
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto
    (isOpen_Ioi (a := (1 : ℝ)))
  have hpos : 0 < gaussianReal 0 v (Ioi 1) := by
    rw [← EReal.preimage_coe_Ioo_top]
    exact gaussianReal_preimage_Ioo_pos 0 hv (EReal.coe_lt_top 1)
  refine ⟨gaussianReal 0 v (Ioi 1), hpos, fun M ↦ ?_⟩
  simp only [Measure.map_id] at hlim
  refine hlim.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [eventually_gt_atTop (M ^ 2)] with n hn
  have hM : (M : ℝ) < √n := Real.lt_sqrt_of_sq_lt (mod_cast hn)
  have hsqrt : 0 < √(n : ℝ) := M.cast_nonneg.trans_lt hM
  refine (Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n)
    measurableSet_Ioi).trans_le (measure_mono fun w hw ↦ ⟨n, hM.trans ?_⟩)
  rw [mem_preimage, mem_Ioi, hmean, mul_zero, sub_zero, ← div_eq_inv_mul,
    one_lt_div hsqrt] at hw
  rwa [position_eq_add_sum, zero_add]

/-- The event that the walk is unbounded above is invariant under dropping the first increment. -/
private theorem bddAbove_range_position_shift_iff (w : ℕ → ℝ) :
    BddAbove (range fun n ↦ position 0 n (shift ℝ w)) ↔
      BddAbove (range fun n ↦ position 0 n w) := by
  -- The positions of the shifted walk are the later positions, translated by the first increment.
  have hstep (n : ℕ) : position 0 (n + 1) w = w 0 + position 0 n (shift ℝ w) := by
    simp [position_eq_add_sum, Finset.sum_range_succ', add_comm]
  simp only [bddAbove_def, forall_mem_range]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨max 0 (w 0 + b), fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ n => exact (hstep n).trans_le (le_max_of_le_right (by linarith [hb n]))
  · rintro ⟨b, hb⟩
    exact ⟨b - w 0, fun n ↦ by linarith [hb (n + 1), hstep n]⟩

/-- A random walk with centered increments of finite positive variance is almost surely unbounded
above. -/
theorem ae_not_bddAbove_range_position (h : μ.CenteredFiniteVariance) (x : ℝ) :
    ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ¬BddAbove (range fun n ↦ position x n w) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]
  -- It suffices to treat the walk started at zero.
  suffices h0 : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ¬BddAbove (range fun n ↦ position 0 n w) by
    filter_upwards [h0] with w hw ⟨b, hb⟩
    refine hw ⟨b - x, forall_mem_range.2 fun n ↦ ?_⟩
    have := forall_mem_range.1 hb n
    simp only [position_eq_add_sum, zero_add] at this ⊢
    linarith
  set E : ℕ → Set (ℕ → ℝ) := fun M ↦ {w | ∃ n, (M : ℝ) < position 0 n w}
  have hE (M : ℕ) : MeasurableSet (E M) := by
    simp only [E, ofPred_exists]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_lt measurable_const (measurable_position_right 0 n)
  have hanti : Antitone E := fun M N hMN w ⟨n, hn⟩ ↦ ⟨n, (Nat.cast_le.2 hMN).trans_lt hn⟩
  have heq : {w : ℕ → ℝ | ¬BddAbove (range fun n ↦ position 0 n w)} = ⋂ M, E M := by
    ext w
    simp only [mem_ofPred_eq, not_bddAbove_iff, exists_range_iff, mem_iInter, E]
    refine ⟨fun hw M ↦ hw M, fun hw b ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_ge b
    exact (hw M).imp fun n hn ↦ hM.trans_lt hn
  have hmeas : MeasurableSet {w : ℕ → ℝ | ¬BddAbove (range fun n ↦ position 0 n w)} :=
    heq ▸ MeasurableSet.iInter hE
  -- The walk is unbounded above with positive probability, uniformly over the levels.
  obtain ⟨c, hc, hcE⟩ := h.exists_pos_forall_le_measure_exists_lt_position
  have hpos : infinitePi (fun _ : ℕ ↦ μ) {w | ¬BddAbove (range fun n ↦ position 0 n w)} ≠ 0 := by
    rw [heq, hanti.measure_iInter (fun M ↦ (hE M).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact (hc.trans_le (le_iInf hcE)).ne'
  -- The event is shift invariant, so ergodicity of the shift makes it almost sure.
  have hinv : shift ℝ ⁻¹' {w | ¬BddAbove (range fun n ↦ position 0 n w)} =
      {w | ¬BddAbove (range fun n ↦ position 0 n w)} := by
    ext w
    exact not_congr (bddAbove_range_position_shift_iff w)
  exact (mem_ae_iff_prob_eq_one hmeas).2
    (((ergodic_shift_infinitePi_const μ).toPreErgodic.prob_eq_zero_or_one
      hmeas.nullMeasurableSet (.of_eq hinv)).resolve_left hpos)

/-- A walk with centered increments of finite positive variance almost surely enters the allowed
half-line at a positive time. -/
theorem ae_exists_position_mem_allowed (h : μ.CenteredFiniteVariance) (strict : Bool) :
    ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∃ n, position 0 (n + 1) w ∈ allowed strict := by
  filter_upwards [h.ae_not_bddAbove_range_position 0] with w hw
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.1 hw 0
  cases n with
  | zero => simp at hn
  | succ n => exact ⟨n, Ioi_subset_allowed strict hn⟩

/-- A random walk with centered increments of finite positive variance is almost surely unbounded
below. -/
theorem ae_not_bddBelow_range_position (h : μ.CenteredFiniteVariance) (x : ℝ) :
    ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ¬BddBelow (range fun n ↦ position x n w) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]
  -- Reflect the increments.
  have hneg : MeasurePreserving (fun (w : ℕ → ℝ) i ↦ -w i) (infinitePi fun _ : ℕ ↦ μ)
      (infinitePi fun _ : ℕ ↦ μ.neg) :=
    ⟨by fun_prop, infinitePi_map_pi (fun _ : ℕ ↦ μ) fun _ ↦ measurable_neg⟩
  filter_upwards [hneg.quasiMeasurePreserving.ae (h.neg.ae_not_bddAbove_range_position (-x))]
    with w hw hb
  refine hw ?_
  obtain ⟨b, hb⟩ := hb
  refine ⟨-b, forall_mem_range.2 fun n ↦ ?_⟩
  rw [position_neg]
  exact neg_le_neg (forall_mem_range.1 hb n)

end MeasureTheory.Measure.CenteredFiniteVariance
