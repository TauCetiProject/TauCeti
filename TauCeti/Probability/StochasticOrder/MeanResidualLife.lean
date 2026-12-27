/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.HazardRate
public import TauCeti.Probability.StochasticOrder.IncreasingConvex
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.ConditionalProbability

/-!
# Mean residual life and increasing convex order

Write `S(t)` for the probability of exceeding `t` and `π(t)` for the stop-loss transform.
The mean residual life order compares `Sν(t) πμ(t)` with `Sμ(t) πν(t)`. This comparison
still holds if the stop-loss threshold is raised while the survival factors stay fixed.
Indeed, the difference of the two sides has nonpositive right derivative wherever positive.
This avoids dividing by a tail probability near an endpoint of the support.

## Main statements

* `TauCeti.MeanResidualLifeLE.increasingConvexOrderLE`: mean residual life order implies
  increasing convex order for probability laws.
* `TauCeti.meanResidualLifeLE_iff_cond_Ioi`: for integrable finite measures the order is
  equivalent to increasing convex order of the two laws conditional on exceeding any common
  threshold of positive survival probability.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorems 4.A.24
  and 4.A.26, pp. 194–195.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ}

/-- The mean residual life inequality persists when only the stop-loss threshold is raised.
The left measure need only have finite mass above the lower threshold. -/
theorem MeanResidualLifeLE.measureReal_mul_integral_max_sub_zero_le
    (h : MeanResidualLifeLE μ ν) {a t : ℝ} (ha : μ (Ioi a) ≠ ∞) (hat : a ≤ t) :
    ν.real (Ioi a) * ∫ x, max (x - t) 0 ∂μ ≤ μ.real (Ioi a) * ∫ x, max (x - t) 0 ∂ν := by
  by_cases ha' : ν (Ioi a) = ∞
  · rw [show ν.real (Ioi a) = 0 by simp [Measure.real, ha'], zero_mul]
    exact mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ le_max_right _ _)
  have := isFiniteMeasure_restrict.mpr ha
  have := isFiniteMeasure_restrict.mpr ha'
  let D := fun x ↦ ν.real (Ioi a) * ∫ y in Ioi a, max (y - x) 0 ∂μ -
    μ.real (Ioi a) * ∫ y in Ioi a, max (y - x) 0 ∂ν
  have hD : Continuous D := (continuous_const.mul (continuous_integral_max_sub_zero _)).sub
    (continuous_const.mul (continuous_integral_max_sub_zero _))
  have dμ := hasDerivWithinAt_integral_max_sub_zero (h.integrable_left.restrict (s := Ioi a))
  have dν := hasDerivWithinAt_integral_max_sub_zero (h.integrable_right.restrict (s := Ioi a))
  have hDa : D a ≤ 0 := by
    simpa only [D, setIntegral_max_sub_zero_Ioi le_rfl] using sub_nonpos.2 (h.le a)
  suffices D t ≤ 0 by
    simpa only [D, setIntegral_max_sub_zero_Ioi hat, sub_nonpos] using this
  -- If D t > 0, compare with a positive affine function ending halfway up to D t.
  by_contra! ht
  let m := D t / (2 * (t - a + 1))
  have hta : 0 < t - a + 1 := by linarith
  have hm : 0 < m := div_pos ht (mul_pos zero_lt_two hta)
  let B := fun x ↦ m * (x - a + 1)
  have hB (x : ℝ) : HasDerivAt B m x := by
    simpa [B] using (((hasDerivAt_id' x).sub_const a).add_const 1).const_mul m
  have he : B t = D t / 2 := by unfold B m; field_simp
  suffices D t ≤ B t by linarith
  refine image_le_of_deriv_right_lt_deriv_boundary (f := D) hD.continuousOn
    (fun x _ ↦ ((dμ x).const_mul (ν.real (Ioi a))).sub ((dν x).const_mul (μ.real (Ioi a))))
    (hDa.trans (show 0 ≤ B a by simpa [B] using hm.le)) hB ?_ (right_mem_Icc.2 hat)
  intro x hx hEq
  have hp : 0 < D x := hEq.symm ▸ mul_pos hm (by linarith [hx.1] : 0 < x - a + 1)
  refine lt_of_le_of_lt ?_ hm
  simp only [D, sub_pos, setIntegral_max_sub_zero_Ioi hx.1] at hp
  have hr (ρ : Measure ℝ) : (ρ.restrict (Ioi a)).real (Ioi x) = ρ.real (Ioi x) := by
    rw [Measure.real, Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi hx.1), Measure.real]
  rw [hr, hr, mul_neg, mul_neg, sub_nonpos, neg_le_neg_iff]
  have hπ : 0 ≤ ∫ y, max (y - x) 0 ∂ν := integral_nonneg fun _ ↦ le_max_right _ _
  rcases (measureReal_nonneg (μ := ν) (s := Ioi x)).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg
  have hlt := mul_lt_mul_of_pos_left hp hz
  rw [mul_left_comm _ (ν.real (Ioi a))] at hlt
  have hlt' := hlt.trans_le
    (mul_le_mul_of_nonneg_left (h.le x) (measureReal_nonneg (μ := ν) (s := Ioi a)))
  by_contra! hgt
  linarith only [hlt', mul_le_mul_of_nonneg_right hgt.le hπ]

/-- **Mean residual life order implies increasing convex order** for probability laws. -/
theorem MeanResidualLifeLE.increasingConvexOrderLE [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : MeanResidualLifeLE μ ν) : IncreasingConvexOrderLE μ ν := by
  refine increasingConvexOrderLE_iff_stopLoss.2 ⟨h.integrable_left, h.integrable_right, fun t ↦ ?_⟩
  have hi : ν.real univ * ∫ x, max (x - t) 0 ∂μ ≤ μ.real univ * ∫ x, max (x - t) 0 ∂ν :=
    le_of_tendsto_of_tendsto ((tendsto_measureReal_Ioi_atBot ν).mul_const _)
      ((tendsto_measureReal_Ioi_atBot μ).mul_const _)
      ((eventually_le_atBot t).mono fun _ ha ↦
        h.measureReal_mul_integral_max_sub_zero_le (measure_ne_top _ _) ha)
  simpa using hi

/-- The stop-loss transform conditional on `x > a` is affine below `a`. Above `a` it is
the original transform divided by the mass above `a`. -/
theorem integral_max_sub_zero_cond_Ioi {a : ℝ} (hμ : IntegrableOn id (Ioi a) μ)
    (ha : μ (Ioi a) ≠ 0) (hf : μ (Ioi a) ≠ ∞) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ[|Ioi a] =
      (∫ x, max (x - max a t) 0 ∂μ) / μ.real (Ioi a) + (max a t - t) := by
  have := cond_isProbabilityMeasure_of_finite ha hf
  have hi := (integrable_cond_iff hf).2 hμ
  have he : (fun x ↦ max (x - t) 0) =ᵐ[μ[|Ioi a]]
      fun x ↦ max (x - max a t) 0 + (max a t - t) := by
    refine ae_cond_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    dsimp only
    rcases le_total a t with h | h
    · simp [max_eq_right h]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.2 (h.trans (le_of_lt hx))),
        max_eq_left (sub_nonneg.2 (le_of_lt hx))]
      ring
  rw [integral_congr_ae he,
    integral_add (hi.max_sub_zero (measure_ne_top _ _)) (integrable_const _),
    integral_const, probReal_univ, one_smul, ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_max_sub_zero_Ioi (le_max_left a t), ENNReal.toReal_inv, smul_eq_mul,
    Measure.real, div_eq_inv_mul]

/-- **Residual lives.** For integrable finite measures, mean residual life order is
increasing convex order of the conditional laws at every threshold that both can exceed. -/
theorem meanResidualLifeLE_iff_cond_Ioi [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    MeanResidualLifeLE μ ν ↔
      ∀ t : ℝ, μ (Ioi t) ≠ 0 → ν (Ioi t) ≠ 0 → IncreasingConvexOrderLE (μ[|Ioi t]) (ν[|Ioi t]) := by
  have key (a : ℝ) (ha : μ (Ioi a) ≠ 0) (ha' : ν (Ioi a) ≠ 0) (t : ℝ) :
      (∫ x, max (x - t) 0 ∂μ[|Ioi a] ≤ ∫ x, max (x - t) 0 ∂ν[|Ioi a]) ↔
        ν.real (Ioi a) * ∫ x, max (x - max a t) 0 ∂μ ≤
          μ.real (Ioi a) * ∫ x, max (x - max a t) 0 ∂ν := by
    rw [integral_max_sub_zero_cond_Ioi hμ.integrableOn ha (measure_ne_top _ _),
      integral_max_sub_zero_cond_Ioi hν.integrableOn ha' (measure_ne_top _ _),
      add_le_add_iff_right]
    have hm : 0 < μ.real (Ioi a) := ENNReal.toReal_pos ha (measure_ne_top _ _)
    have hn : 0 < ν.real (Ioi a) := ENNReal.toReal_pos ha' (measure_ne_top _ _)
    rw [div_le_div_iff₀ hm hn, mul_comm, mul_comm _ (μ.real (Ioi a))]
  constructor
  · intro h a ha ha'
    have := cond_isProbabilityMeasure ha
    have := cond_isProbabilityMeasure ha'
    refine increasingConvexOrderLE_iff_stopLoss.2
      ⟨(integrable_cond_iff (measure_ne_top _ _)).2 hμ.integrableOn,
       (integrable_cond_iff (measure_ne_top _ _)).2 hν.integrableOn, fun t ↦ (key a ha ha' t).2 ?_⟩
    exact h.measureReal_mul_integral_max_sub_zero_le (measure_ne_top _ _) (le_max_left _ _)
  · intro h
    refine meanResidualLifeLE_def.2 ⟨hμ, hν, fun a ↦ ?_⟩
    by_cases ha : μ (Ioi a) = 0
    · rw [← setIntegral_max_sub_zero_Ioi (μ := μ) (le_refl a), Measure.restrict_eq_zero.2 ha]
      simp [Measure.real, ha]
    by_cases ha' : ν (Ioi a) = 0
    · rw [show ν.real (Ioi a) = 0 by simp [Measure.real, ha'], zero_mul]
      exact mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ le_max_right _ _)
    simpa only [max_self] using (key a ha ha' a).1 ((h a ha ha').integral_max_sub_zero_le a)

end TauCeti
