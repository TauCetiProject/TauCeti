/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals against the rescaled Cauchy kernel `it / (x + it)`

For `h : ℝ → ℂ` integrable with respect to a measure `μ`, the kernels `x ↦ it / (x + it)` are
bounded by `1` and tend to `1` pointwise as `t → ∞`, so `∫ h(x) · it / (x + it) dμ(x) → ∫ h dμ`
by dominated convergence
(`MeasureTheory.Integrable.tendsto_integral_mul_mul_I_div_ofReal_add_mul_I`). Consequently, if
`∫ h(x) / (x + it) dμ(x) = 0` for all large `t`, then `∫ h dμ = 0`
(`MeasureTheory.Integrable.integral_eq_zero_of_eventually_integral_div_ofReal_add_mul_I_eq_zero`).
-/

public section

open Complex Filter MeasureTheory Topology

namespace MeasureTheory.Integrable

/-- For `h : ℝ → ℂ` integrable with respect to `μ`, `∫ h(x) · it / (x + it) dμ(x) → ∫ h dμ` as
`t → ∞`. -/
theorem tendsto_integral_mul_mul_I_div_ofReal_add_mul_I {μ : Measure ℝ} {h : ℝ → ℂ}
    (hh : Integrable h μ) :
    Tendsto (fun t : ℝ ↦ ∫ x, h x * (t * I / (x + t * I)) ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) := by
  have hne {t : ℝ} (ht : 0 < t) (x : ℝ) : (x : ℂ) + t * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_im, zero_add] at this
    exact ht.ne' this
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖h x‖) ?_ ?_ hh.norm
    (.of_forall fun x ↦ ?_)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact hh.1.mul (Continuous.div₀ (by fun_prop) (by fun_prop) (hne ht)).aestronglyMeasurable
  · refine .of_forall fun t ↦ .of_forall fun x ↦ ?_
    rw [norm_mul, norm_div]
    refine mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ ?_ (norm_nonneg _))
    calc ‖(t : ℂ) * I‖ = |((x : ℂ) + t * I).im| := by
          simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, add_im, ofReal_im,
            mul_I_im, ofReal_re, zero_add]
      _ ≤ _ := abs_im_le_norm _
  · have h1 : Tendsto (fun t : ℝ ↦ (x : ℂ) / (t * I)) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ ↦ (x : ℂ) / I * ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.ofReal).const_mul ((x : ℂ) / I)
      refine this.congr fun t ↦ ?_
      push_cast
      ring
    have h2 : Tendsto (fun t : ℝ ↦ h x * ((x : ℂ) / (t * I) + 1)⁻¹) atTop (𝓝 (h x)) := by
      simpa using ((h1.add_const 1).inv₀ (by simp)).const_mul (h x)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hn : (t : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ht.ne') I_ne_zero
    rw [div_add_one hn, inv_div]

/-- If `h : ℝ → ℂ` is integrable with respect to `μ` and `∫ h(x) / (x + it) dμ(x) = 0` for all
large `t`, then `∫ h dμ = 0`. -/
theorem integral_eq_zero_of_eventually_integral_div_ofReal_add_mul_I_eq_zero {μ : Measure ℝ}
    {h : ℝ → ℂ} (hh : Integrable h μ)
    (h0 : ∀ᶠ t : ℝ in atTop, ∫ x, h x / ((x : ℂ) + t * I) ∂μ = 0) :
    ∫ x, h x ∂μ = 0 := by
  refine tendsto_nhds_unique hh.tendsto_integral_mul_mul_I_div_ofReal_add_mul_I
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [h0] with t ht
  calc (0 : ℂ) = (t * I) * ∫ x, h x / ((x : ℂ) + t * I) ∂μ := by rw [ht, mul_zero]
    _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)

end MeasureTheory.Integrable
