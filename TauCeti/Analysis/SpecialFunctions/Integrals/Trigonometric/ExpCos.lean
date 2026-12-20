/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Period integrals of `exp (-c (1 - cos u))`

As `c → ∞`, the integrand tends to zero away from multiples of `2π`. Dominated convergence
then gives the limit of its integral over one period.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti

/-- For `c ≥ 0`, the function `exp (-c (1 - cos u))` has norm at most `1`. -/
theorem norm_exp_neg_mul_one_sub_cos_le_one {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    ‖Real.exp (-(c * (1 - Real.cos u)))‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hc (sub_nonneg.2 (Real.cos_le_one u))

/-- The integral over a period of `exp (-c (1 - cos u))` tends to `0` as `c → ∞`. -/
theorem tendsto_integral_exp_neg_mul_one_sub_cos :
    Tendsto (fun c : ℝ ↦ ∫ u in (0 : ℝ)..2 * π, Real.exp (-(c * (1 - Real.cos u)))) atTop
      (𝓝 0) := by
  suffices h : Tendsto (fun c : ℝ ↦ ∫ u in (0 : ℝ)..2 * π, Real.exp (-(c * (1 - Real.cos u)))) atTop
      (𝓝 (∫ _ in (0 : ℝ)..2 * π, (0 : ℝ))) by
    rwa [intervalIntegral.integral_zero] at h
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun c ↦ ?_) ?_ intervalIntegrable_const ?_
  · exact (by fun_prop : Continuous fun u ↦
      Real.exp (-(c * (1 - Real.cos u)))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with c hc
    exact ae_of_all _ fun u _ ↦ norm_exp_neg_mul_one_sub_cos_le_one hc u
  · -- Off the null set `{2 π}` the cosine is less than `1`.
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (2 * π))] with u hu hmem
    rw [uIoc_of_le Real.two_pi_pos.le] at hmem
    have hcos : 0 < 1 - Real.cos u := by
      refine sub_pos.2 ((Real.cos_le_one u).lt_of_ne fun h ↦ hmem.1.ne' ?_)
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hmem.1, Real.pi_pos])
        (hmem.2.lt_of_ne hu)).1 h
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hcos)

end TauCeti
