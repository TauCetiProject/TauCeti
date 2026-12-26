/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor

/-!
# Integrals of compensated imaginary exponentials

For a real square integrable `f`, the second order Taylor expansion of `exp (i y)` at `0` passes
under the integral sign: scaling `f` by `1 / √r` and the measure by `r`, the integral of
`exp (i y) - 1 - i y` tends to `-(∫ f²) / 2` as `r → ∞`.

## Main results

* `TauCeti.MeasureTheory.tendsto_integral_cexp_div_sqrt_sub_one_sub`:
  `r ∫ (exp (i f / √r) - 1 - i f / √r) dΛ → -(∫ f² dΛ) / 2` as `r → ∞`.
-/

public section

open Filter MeasureTheory Complex
open scoped NNReal Topology

namespace TauCeti.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {Λ : Measure X} {f : X → ℝ}

/-- For a square integrable real `f`, the compensated exponents `exp (i f / √r) - 1 - i f / √r`,
integrated against `r Λ`, converge to `-(∫ f² dΛ) / 2` as `r → ∞`. -/
theorem tendsto_integral_cexp_div_sqrt_sub_one_sub (hf : MemLp f 2 Λ) :
    Tendsto (fun r : ℝ≥0 ↦ ∫ x, (cexp (I * (f x / √r : ℝ)) - 1 - I * (f x / √r : ℝ)) ∂(r • Λ))
      atTop (𝓝 (-(∫ x, f x ^ 2 ∂Λ : ℝ) / 2)) := by
  have hlim : (-(∫ x, f x ^ 2 ∂Λ : ℝ) / 2 : ℂ) = ∫ x, (-(f x ^ 2 : ℝ) / 2 : ℂ) ∂Λ := by
    rw [integral_div, integral_neg, integral_complex_ofReal]
  simp_rw [integral_smul_nnreal_measure, NNReal.smul_def, ← integral_smul, hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ f x ^ 2 / 2)
    (.of_forall fun r ↦ ?_) ?_ (hf.integrable_sq.div_const 2) (.of_forall fun x ↦ ?_)
  · exact (by fun_prop : Continuous fun y : ℝ ↦
      (r : ℝ) • (cexp (I * (y / √r : ℝ)) - 1 - I * (y / √r : ℝ))).comp_aestronglyMeasurable
        hf.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with r hr
    refine .of_forall fun x ↦ ?_
    have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
    calc ‖(r : ℝ) • (cexp (I * (f x / √r : ℝ)) - 1 - I * (f x / √r : ℝ))‖
        = r * ‖cexp ((f x / √r : ℝ) * I) - 1 - (f x / √r : ℝ) * I‖ := by
          rw [mul_comm I, norm_smul, Real.norm_of_nonneg hr'.le]
      _ ≤ r * ((f x / √r) ^ 2 / 2) := by
          gcongr
          exact norm_exp_ofReal_mul_I_sub_one_sub_le _
      _ = f x ^ 2 / 2 := by
          rw [div_pow, Real.sq_sqrt hr'.le]
          field_simp
  · have hsqrt : Tendsto (fun r : ℝ≥0 ↦ (√r)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)), ?_⟩
      filter_upwards [eventually_gt_atTop 0] with r hr
      exact inv_ne_zero (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hr)).ne'
    refine ((tendsto_exp_mul_I_sub_one_sub_div_sq (f x)).comp hsqrt).congr fun r ↦ ?_
    simp only [Function.comp_apply, inv_pow, Real.sq_sqrt r.coe_nonneg, real_smul,
      div_eq_mul_inv, ofReal_mul, ofReal_inv, inv_inv]
    ring_nf

end TauCeti.MeasureTheory
