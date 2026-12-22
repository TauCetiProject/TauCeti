/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Mean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Stability of the period mean

For a periodic function, `Function.Periodic.intervalAverage_eq_mean` and
`Function.Periodic.mean_comp_add_left` express phase invariance in the two forms used for
translated intervals and translated fields.

`TendstoUniformlyOn.tendsto_mean` allows uniform approximation on just one period before
taking the mean. It applies to interval-integrable functions without continuity assumptions.
-/

public section

open Filter MeasureTheory
open scoped Interval Topology

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ} {f : ℝ → E}

/-- The average over any interval of one period equals the mean based at zero. -/
theorem _root_.Function.Periodic.intervalAverage_eq_mean (hf : Function.Periodic f P) (a : ℝ) :
    (⨍ t in a..a + P, f t) = mean P f := by
  rw [interval_average_eq, add_sub_cancel_left, hf.intervalIntegral_add_eq a 0, zero_add,
    mean_eq_smul_integral]

/-- Changing the initial phase of a periodic function preserves its mean. -/
theorem _root_.Function.Periodic.mean_comp_add_left (hf : Function.Periodic f P) (α : ℝ) :
    mean P (fun t => f (α + t)) = mean P f := by
  rw [mean_eq_smul_integral, intervalIntegral.integral_comp_add_left, add_zero,
    ← hf.intervalAverage_eq_mean α, interval_average_eq, add_sub_cancel_left]

/-- Uniform convergence on one period implies convergence of the means when the
approximants are eventually integrable over that period. -/
theorem _root_.TendstoUniformlyOn.tendsto_mean {ι : Type*} {l : Filter ι} {F : ι → ℝ → E}
    (h : TendstoUniformlyOn F f l [[0, P]])
    (hF : ∀ᶠ i in l, IntervalIntegrable (F i) volume 0 P) :
    Tendsto (fun i => mean P (F i)) l (𝓝 (mean P f)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hf : IntervalIntegrable f volume 0 P := by
    -- A sequence suffices for measurability even when the filter is not countably generated.
    choose i hi hdist using fun n : ℕ =>
      (hF.and (Metric.tendstoUniformlyOn_iff.mp h (1 / (n + 1 : ℝ)) (by positivity))).exists
    rw [intervalIntegrable_iff]
    have hint := fun n => intervalIntegrable_iff.mp (hi n)
    refine ((hint 0).norm.add
      (intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ))))).mono' ?_ ?_
    · apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hint n).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun n => dist_nonneg)
        (fun n => (dist_comm _ _).le.trans (hdist n t (Set.uIoc_subset_uIcc ht)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      apply norm_le_norm_add_const_of_dist_le
      simpa using (hdist 0 t (Set.uIoc_subset_uIcc ht)).le
  have hsub := h.sub (TauCeti.tendstoUniformlyOn_const f l [[0, P]])
  rw [sub_self] at hsub
  simp_rw [mean_eq_smul_integral]
  apply tendsto_const_nhds.smul
  refine tendsto_sub_nhds_zero_iff.mp
    ((hsub.tendsto_intervalIntegral_nhds_zero (μ := volume)).congr' ?_)
  filter_upwards [hF] with i hi
  simp only [Pi.sub_apply, intervalIntegral.integral_sub hi hf]

end TauCeti.PeriodicAveraging
