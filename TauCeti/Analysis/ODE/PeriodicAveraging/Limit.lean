/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Mean
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.ODE.PeriodicAveraging.Primitive
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform convergence to the period mean

Averages of a periodic function over long intervals converge to its period mean
uniformly in the starting point. For integrable functions the error in the
integral is the difference of two values of a bounded periodic primitive.
This gives the time average of an observable along a periodic orbit.
-/

public section

open Filter MeasureTheory Set

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ} {f : ℝ → E}

/-- For a function integrable over one period, the error in its integral
relative to the mean is bounded independently of both endpoints. -/
theorem exists_norm_integral_sub_smul_mean_le (hp : Function.Periodic f P)
    (hP : P ≠ 0) (hf : IntervalIntegrable f volume 0 P) :
    ∃ C : ℝ, ∀ a b : ℝ, ‖(∫ t in a..b, f t) - (b - a) • mean P f‖ ≤ C := by
  by_cases hE : CompleteSpace E
  swap
  · refine ⟨0, fun a b ↦ ?_⟩
    rw [mean_of_not_completeSpace hE, smul_zero, sub_zero,
      intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_of_not_completeSpace hE,
      smul_zero, norm_zero]
  have hi := hp.intervalIntegrable₀ hP hf
  have hsub := fun a b ↦ (hi a b).sub (intervalIntegrable_const (c := mean P f))
  have hc : Continuous (primitive P f) := by
    rw [show primitive P f = _ from funext (primitive_def P f)]
    exact intervalIntegral.continuous_primitive hsub 0
  have hper := primitive_periodic hp hf
  have hk : IsCompact (range (primitive P f)) := by
    rcases hP.lt_or_gt with hn | hn
    · rw [← hper.neg.image_Icc (neg_pos.mpr hn) 0]
      exact isCompact_Icc.image hc
    · rw [← hper.image_Icc hn 0]
      exact isCompact_Icc.image hc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨C + C, fun a b ↦ ?_⟩
  have he : primitive P f b - primitive P f a =
      (∫ t in a..b, f t) - (b - a) • mean P f := by
    rw [primitive_def, primitive_def, intervalIntegral.integral_interval_sub_left
      (hsub 0 b) (hsub 0 a), intervalIntegral.integral_sub (hi a b) intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [← he]
  exact (norm_sub_le ..).trans
    (add_le_add (hC _ (mem_range_self b)) (hC _ (mem_range_self a)))

/-- The average on an interval of length `T` tends to the period mean as `T` tends
to infinity, uniformly in its starting point. If the function is not integrable
on one period, both the mean and all sufficiently long averages are zero by convention. -/
theorem tendstoUniformly_intervalAverage (hp : Function.Periodic f P) (hP : P ≠ 0) :
    TendstoUniformly (fun T a : ℝ ↦ ⨍ t in a..a + T, f t) (fun _ ↦ mean P f) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_cases hf : IntervalIntegrable f volume 0 P
  · obtain ⟨C, hC⟩ := exists_norm_integral_sub_smul_mean_le hp hP hf
    have ht : Tendsto (fun T : ℝ ↦ C / T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hε)] with T hT he
    intro a
    rw [dist_comm, dist_eq_norm, interval_average_eq, add_sub_cancel_left]
    have hb := hC a (a + T)
    rw [add_sub_cancel_left] at hb
    have heq : T⁻¹ • (∫ t in a..a + T, f t) - mean P f =
        T⁻¹ • ((∫ t in a..a + T, f t) - T • mean P f) := by
      rw [smul_sub, inv_smul_smul₀ hT.ne']
    rw [heq, norm_smul, norm_inv, Real.norm_of_nonneg hT.le, ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hb hT.le).trans_lt he
  filter_upwards [eventually_ge_atTop |P|] with T hT
  intro a
  have hn : ¬IntervalIntegrable f volume a (a + T) := by
    intro hi
    apply hf
    have ha : Function.Periodic f |P| := by
      rcases abs_choice P with e | e
      · rwa [e]
      · rw [e]
        exact hp.neg
    refine ha.intervalIntegrable (abs_ne_zero.mpr hP) (t := a) (hi.mono_set ?_) 0 P
    rw [uIcc_of_le (le_add_of_nonneg_right (abs_nonneg P)),
      uIcc_of_le (le_add_of_nonneg_right ((abs_nonneg P).trans hT))]
    exact Icc_subset_Icc_right (add_le_add_right hT _)
  rw [mean_eq_smul_integral, interval_average_eq, intervalIntegral.integral_undef hf,
    intervalIntegral.integral_undef hn, smul_zero, smul_zero, dist_self]
  exact hε

end TauCeti.PeriodicAveraging
