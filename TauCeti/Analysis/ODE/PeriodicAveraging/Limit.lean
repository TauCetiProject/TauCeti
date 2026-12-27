/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Mean
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.ODE.PeriodicAveraging.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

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
theorem _root_.Function.Periodic.exists_norm_integral_sub_smul_mean_le (hp : Function.Periodic f P)
    (hP : P ≠ 0) (hf : IntervalIntegrable f volume 0 P) :
    ∃ C : ℝ, ∀ a b : ℝ, ‖(∫ t in a..b, f t) - (b - a) • mean P f‖ ≤ C := by
  by_cases hE : CompleteSpace E
  swap
  · refine ⟨0, fun a b ↦ ?_⟩
    rw [mean_of_not_completeSpace hE, smul_zero, sub_zero,
      intervalIntegral.integral_of_not_completeSpace hE, norm_zero]
  have hi := hp.intervalIntegrable₀ hP hf
  have hsub := fun a b ↦ (hi a b).sub (intervalIntegrable_const (c := mean P f))
  have hc : Continuous (primitive P f) := by
    rw [funext (primitive_def P f)]
    exact intervalIntegral.continuous_primitive hsub 0
  have hper := primitive_periodic hp hf
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (hper.isBounded_of_continuous hP hc)
  refine ⟨C, fun a b ↦ ?_⟩
  have he : primitive P f b - primitive P f a =
      (∫ t in a..b, f t) - (b - a) • mean P f := by
    rw [primitive_def, primitive_def, intervalIntegral.integral_interval_sub_left
      (hsub 0 b) (hsub 0 a), intervalIntegral.integral_sub (hi a b) intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [← he, ← dist_eq_norm]
  exact hC b a

/-- The average on an interval of length `T` tends to the period mean as `T` tends
to infinity, uniformly in its starting point. If the function is not integrable
on one period, both the mean and all sufficiently long averages are zero by convention. -/
theorem _root_.Function.Periodic.tendstoUniformly_intervalAverage
    (hp : Function.Periodic f P) (hP : P ≠ 0) :
    TendstoUniformly (fun T a : ℝ ↦ ⨍ t in a..a + T, f t) (fun _ ↦ mean P f) atTop := by
  by_cases hf : IntervalIntegrable f volume 0 P
  · obtain ⟨C, hC⟩ := hp.exists_norm_integral_sub_smul_mean_le hP hf
    have ht : Tendsto (fun T : ℝ ↦ C / T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply TauCeti.tendstoUniformly_of_eventually_norm_sub_le ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    intro a
    rw [interval_average_eq, add_sub_cancel_left]
    have hb := hC a (a + T)
    rw [add_sub_cancel_left] at hb
    have heq : T⁻¹ • (∫ t in a..a + T, f t) - mean P f =
        T⁻¹ • ((∫ t in a..a + T, f t) - T • mean P f) := by
      rw [smul_sub, inv_smul_smul₀ hT.ne']
    rw [heq, TauCeti.norm_inv_smul_of_nonneg hT.le]
    exact div_le_div_of_nonneg_right hb hT.le
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop |P|] with T hT
  intro a
  have hn : ¬IntervalIntegrable f volume a (a + T) := by
    intro hi
    apply hf
    have ha : Function.Periodic f |P| := abs_by_cases (Function.Periodic f) hp hp.neg
    refine ha.intervalIntegrable (abs_ne_zero.mpr hP) (t := a) (hi.mono_set ?_) 0 P
    rw [uIcc_of_le (le_add_of_nonneg_right (abs_nonneg P)),
      uIcc_of_le (le_add_of_nonneg_right ((abs_nonneg P).trans hT))]
    exact Icc_subset_Icc_right (add_le_add_right hT _)
  rw [mean_eq_smul_integral, interval_average_eq, intervalIntegral.integral_undef hf,
    intervalIntegral.integral_undef hn, smul_zero, smul_zero, dist_self]
  exact hε

end TauCeti.PeriodicAveraging
