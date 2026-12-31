/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.CStarAlgebra.Trace.ZeroAtInfty
public import TauCeti.Examples.Analysis.CStarAlgebra.PedersenIdeal.ZeroAtInfty
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Checks: the domains of the Lebesgue trace on `C₀(ℝ, ℂ)`

For the trace `τ(f) = ∫ f dt` on `C₀(ℝ, ℂ)` given by Lebesgue measure
(`MeasureTheory.Measure.integralTrace`), the domain `𝔪_τ` is strictly larger than the Pedersen
ideal, and the square-integrable ideal `𝔫_τ` is strictly larger than `𝔪_τ`:

* the Gaussian `t ↦ exp(-t²)` lies in `𝔪_τ` (`TauCeti.TraceExamples.gaussian_mem_domain`), but not
  in the Pedersen ideal, which consists of the functions with compact support
  (`TauCeti.PedersenIdealZeroAtInftyExample.gaussian_notMem_pedersenIdeal`);
* the positive function `t ↦ (1 + t²)^(-1/2)` lies in `𝔫_τ`, but not in `𝔪_τ`
  (`TauCeti.TraceExamples.invSqrt_mem_sqIntegrable`,
  `TauCeti.TraceExamples.invSqrt_notMem_domain`).
-/

public section

open Filter MeasureTheory TauCeti.PedersenIdealZeroAtInftyExample
open scoped CStarAlgebra ComplexOrder Topology ZeroAtInfty

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

namespace TauCeti.TraceExamples

/-- The function `t ↦ (1 + t²)^(-1/2)` in `C₀(ℝ, ℂ)`. -/
noncomputable def invSqrt : C₀(ℝ, ℂ) where
  toFun t := ((√(1 + t ^ 2))⁻¹ : ℝ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity)
  zero_at_infty' := by
    rw [← Complex.ofReal_zero]
    refine (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp ?_)
    refine tendsto_atTop_mono' _ (.of_forall fun t ↦ ?_) (tendsto_norm_cocompact_atTop (E := ℝ))
    exact Real.le_sqrt_of_sq_le (by simp)

/-- The value of `invSqrt`. -/
@[simp]
theorem invSqrt_apply (t : ℝ) : invSqrt t = ((√(1 + t ^ 2))⁻¹ : ℝ) :=
  (rfl)

/-- The Gaussian lies in the domain of the Lebesgue trace. -/
theorem gaussian_mem_domain : gaussian ∈ domain (volume : Measure ℝ).integralTrace :=
  Measure.mem_domain_integralTrace_iff.2 <|
    (integrable_exp_neg_mul_sq one_pos).ofReal.congr (.of_forall fun t ↦ by simp)

/-- The function `t ↦ (1 + t²)^(-1/2)` is square-integrable for the Lebesgue trace. -/
theorem invSqrt_mem_sqIntegrable :
    invSqrt ∈ sqIntegrable (volume : Measure ℝ).integralTrace := by
  rw [Measure.mem_sqIntegrable_integralTrace_iff,
    memLp_two_iff_integrable_sq_norm (map_continuous _).aestronglyMeasurable]
  refine integrable_inv_one_add_sq.congr (.of_forall fun t ↦ ?_)
  simp [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]

/-- The function `t ↦ (1 + t²)^(-1/2)` does not lie in the domain of the Lebesgue trace. -/
theorem invSqrt_notMem_domain :
    invSqrt ∉ domain (volume : Measure ℝ).integralTrace := by
  rw [Measure.mem_domain_integralTrace_iff]
  intro h
  -- On `(1, ∞)` the function is at least `t⁻¹ / 2`.
  refine not_integrableOn_Ioi_inv (a := 1) ?_
  refine (h.integrableOn.norm.const_mul 2).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have hsqrt : √(1 + t ^ 2) ≤ 2 * t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [invSqrt_apply, Complex.norm_real, norm_inv, norm_inv, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

end TauCeti.TraceExamples
