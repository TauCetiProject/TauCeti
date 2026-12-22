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

A change of the initial phase or of the time scale leaves the averaged equation unchanged.
For a periodic function, `Function.Periodic.intervalAverage_eq_mean` and
`Function.Periodic.mean_comp_add_left` express phase invariance in the two forms used for
translated intervals and translated fields. `PeriodicAveraging.mean_comp_div` rescales time
and the averaging interval together, even for a nonperiodic integrand.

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

/-- Stretching time and the averaging interval by the same nonzero factor preserves the
mean. A negative factor also reverses the orientation of the interval. -/
theorem mean_comp_div (P : ℝ) (f : ℝ → E) {c : ℝ} (hc : c ≠ 0) :
    mean (c * P) (fun t => f (t / c)) = mean P f := by
  rw [mean_eq_smul_integral, intervalIntegral.integral_comp_div f hc, zero_div,
    mul_div_cancel_left₀ _ hc, smul_smul, mean_eq_smul_integral]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- Uniform convergence on one period implies convergence of the means when the limit
and eventually the approximants are integrable over that period. -/
theorem _root_.TendstoUniformlyOn.tendsto_mean {ι : Type*} {l : Filter ι} {F : ι → ℝ → E}
    (h : TendstoUniformlyOn F f l [[0, P]]) (hf : IntervalIntegrable f volume 0 P)
    (hF : ∀ᶠ i in l, IntervalIntegrable (F i) volume 0 P) :
    Tendsto (fun i => mean P (F i)) l (𝓝 (mean P f)) := by
  have hsub := h.sub (TauCeti.tendstoUniformlyOn_const f l [[0, P]])
  rw [sub_self] at hsub
  simp_rw [mean_eq_smul_integral]
  apply tendsto_const_nhds.smul
  refine tendsto_sub_nhds_zero_iff.mp
    ((hsub.tendsto_intervalIntegral_nhds_zero (μ := volume)).congr' ?_)
  filter_upwards [hF] with i hi
  simp only [Pi.sub_apply, intervalIntegral.integral_sub hi hf]

end TauCeti.PeriodicAveraging
