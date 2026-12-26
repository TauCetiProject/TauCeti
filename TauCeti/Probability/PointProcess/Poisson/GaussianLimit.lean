/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Probability.PointProcess.Poisson.CharacteristicFunctional

/-!
# The Gaussian limit of Poisson integrals at high intensity

Let `Nᵢ` be Poisson random measures with intensities `rᵢ Λ`, where `rᵢ → ∞`, and let `f` be real,
integrable and square integrable against `Λ`. The integral `∫ f dNᵢ` has mean `rᵢ ∫ f dΛ` and
variance `rᵢ ∫ f² dΛ`, and the standardised integrals are asymptotically Gaussian:

`𝔼 exp (i (∫ f dNᵢ - rᵢ ∫ f dΛ) / √rᵢ) → exp (-(∫ f² dΛ) / 2)`.

The right-hand side is the characteristic function at `1` of the centred normal law of variance
`∫ f² dΛ`; the limit at a frequency `u` is the statement for `u f`. No σ-finiteness of `Λ` is
needed, and the `Nᵢ` may live on different probability spaces.

## Main results

* `TauCeti.Probability.tendsto_integral_cexp_div_sqrt_sub_one_sub`: the limit of the exponents,
  `r ∫ (exp (i f / √r) - 1 - i f / √r) dΛ → -(∫ f² dΛ) / 2` as `r → ∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.tendsto_integral_cexp_standardized`: the Gaussian
  limit.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Chapter 12 (the integrals `∫ f dN` and their covariance).
-/

public section

open Filter MeasureTheory Complex
open scoped NNReal Topology

namespace TauCeti.Probability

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

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {N : ∀ i, Ω i → Measure X} {r : ι → ℝ≥0} {l : Filter ι}

/-- **The Gaussian limit at high intensity.** Let `N i` be Poisson random measures with
intensities `r i • Λ`, where `r i → ∞`. For `f` integrable and square integrable against `Λ`, the
characteristic function at `1` of `(∫ f dNᵢ - rᵢ ∫ f dΛ) / √rᵢ` converges to that of the centred
normal law of variance `∫ f² dΛ`. -/
theorem IsPoissonRandomMeasure.tendsto_integral_cexp_standardized
    (h : ∀ i, IsPoissonRandomMeasure (P i) (N i) (r i • Λ)) (hr : Tendsto r l atTop)
    (hf : Integrable f Λ) (hf₂ : MemLp f 2 Λ) :
    Tendsto (fun i ↦ ∫ ω, cexp (I * (((∫ x, f x ∂N i ω) - r i * ∫ x, f x ∂Λ) / √(r i) : ℝ)) ∂P i)
      l (𝓝 (cexp (-(∫ x, f x ^ 2 ∂Λ : ℝ) / 2))) := by
  refine ((continuous_exp.tendsto _).comp
    ((tendsto_integral_cexp_div_sqrt_sub_one_sub hf₂).comp hr)).congr fun i ↦ ?_
  have hfi : Integrable (fun x ↦ f x / √(r i)) (r i • Λ) :=
    (hf.div_const _).smul_measure_nnreal
  rw [Function.comp_apply, Function.comp_apply,
    ← (h i).integral_cexp_integral_sub_integral hfi]
  simp only [integral_div, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, sub_div,
    mul_div_assoc]

end TauCeti.Probability
