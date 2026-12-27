/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Moments.Variance

/-!
# Variance bounds from the moment generating function at opposite points

For a real random variable `X` on a probability space,
`1 + t² Var[X] ≤ E[exp (t X)] E[exp (-t X)]` for every `t` at which both exponential moments are
finite (`ProbabilityTheory.one_add_sq_mul_variance_le_mgf_mul_mgf_neg`). The right-hand side is
the expectation of `cosh (t (X - X'))` for an independent copy `X'` of `X`, and
`1 + x² / 2 ≤ cosh x`.

An upper bound `φ (t ^ 2)` on the product along some `t → 0`, with `φ 0 = 1`, therefore bounds the
variance by the right derivative of `φ` at zero
(`ProbabilityTheory.variance_le_of_mgf_mul_mgf_neg_le`). This is how a variance bound is read off
from an inequality for exponential functions, such as a consequence of the Prékopa–Leindler
inequality.

## References

Adapted from LML (https://github.com/anhhuyalex/LML at commit
17b73482f81dcb13d3aa15f20212dd7fcdfef6e2), file
`LeanMachineLearning/ForMathlib/Probability/Moments/LogConcave/Poincare.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {t : ℝ}

/-- If `exp (t X)` and `exp (-t X)` are integrable, then the product of their expectations is at
least `1 + t² Var[X]`. -/
theorem one_add_sq_mul_variance_le_mgf_mul_mgf_neg
    (hpos : Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hneg : Integrable (fun ω ↦ Real.exp (-t * X ω)) μ) :
    1 + t ^ 2 * variance X μ ≤ mgf X μ t * mgf X μ (-t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hXm : AEMeasurable X μ := by
    refine aemeasurable_of_integrable_exp_mul ht.symm ?_ hpos
    simp
  have hsq : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa only [sq_abs] using integrable_pow_abs_of_integrable_exp_mul ht hpos hneg 2
  have hX : MemLp X 2 μ := (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).2 hsq
  -- Symmetrize the product of the two moment generating functions over independent copies.
  have h₁ : Integrable (fun z : Ω × Ω ↦ Real.exp (t * X z.1) * Real.exp (-t * X z.2))
      (μ.prod μ) := hpos.mul_prod hneg
  have h₂ : Integrable (fun z : Ω × Ω ↦ Real.exp (-t * X z.1) * Real.exp (t * X z.2))
      (μ.prod μ) := hneg.mul_prod hpos
  have hprod : mgf X μ t * mgf X μ (-t) =
      ∫ z, Real.cosh (t * (X z.1 - X z.2)) ∂μ.prod μ := by
    have hcosh (z : Ω × Ω) : Real.cosh (t * (X z.1 - X z.2)) =
        (Real.exp (t * X z.1) * Real.exp (-t * X z.2) +
          Real.exp (-t * X z.1) * Real.exp (t * X z.2)) / 2 := by
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    simp_rw [hcosh]
    rw [integral_div, integral_add h₁ h₂,
      integral_prod_mul (fun ω ↦ Real.exp (t * X ω)) (fun ω ↦ Real.exp (-t * X ω)),
      integral_prod_mul (fun ω ↦ Real.exp (-t * X ω)) (fun ω ↦ Real.exp (t * X ω))]
    simp only [mgf]
    ring
  have hdiff : Integrable (fun z : Ω × Ω ↦ (X z.1 - X z.2) ^ 2) (μ.prod μ) := by
    simpa using hX.integrable_norm_sub_sq_prod
  have hvar : ∫ z, (X z.1 - X z.2) ^ 2 ∂μ.prod μ = 2 * variance X μ := by
    simpa [variance_eq_sub hX] using TauCeti.integral_norm_sub_sq_prod hX
  calc 1 + t ^ 2 * variance X μ
      = ∫ z, (1 + t ^ 2 / 2 * (X z.1 - X z.2) ^ 2) ∂μ.prod μ := by
        rw [integral_add (integrable_const _) (hdiff.const_mul _), integral_const_mul, hvar]
        simp
        ring
    _ ≤ ∫ z, Real.cosh (t * (X z.1 - X z.2)) ∂μ.prod μ := by
        refine integral_mono ((integrable_const _).add (hdiff.const_mul _)) ?_ fun z ↦ ?_
        · refine ((h₁.add h₂).div_const 2).congr (.of_forall fun z ↦ ?_)
          simp only [Pi.add_apply]
          rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
          ring_nf
        · refine le_trans (le_of_eq ?_) (Real.one_add_sq_div_two_le_cosh _)
          ring
    _ = mgf X μ t * mgf X μ (-t) := hprod.symm

/-- If `E[exp (t X)] E[exp (-t X)] ≤ φ (t ^ 2)` for arbitrarily small `t > 0`, where `φ 0 = 1`, then
the variance of `X` is at most the right derivative of `φ` at zero. -/
theorem variance_le_of_mgf_mul_mgf_neg_le (hX : 0 ∈ interior (integrableExpSet X μ))
    {φ : ℝ → ℝ} {d : ℝ} (hφ₀ : φ 0 = 1) (hφ : HasDerivWithinAt φ d (Ioi 0) 0)
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), mgf X μ t * mgf X μ (-t) ≤ φ (t ^ 2)) :
    variance X μ ≤ d := by
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using pow_pos (mem_Ioi.1 ht) 2
  have hslope := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ).comp hsq
  have hint : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ integrableExpSet X μ := mem_interior_iff_mem_nhds.1 hX
  have hint' : ∀ᶠ t in 𝓝 (0 : ℝ), -t ∈ integrableExpSet X μ :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hint
  refine ge_of_tendsto_of_frequently hslope ?_
  refine (h.and_eventually (((hint.and hint').filter_mono nhdsWithin_le_nhds).and
    eventually_mem_nhdsWithin)).mono ?_
  rintro t ⟨ht, ⟨hpos, hneg⟩, ht₀⟩
  have ht₂ : 0 < t ^ 2 := pow_pos (mem_Ioi.1 ht₀) 2
  have hvar := one_add_sq_mul_variance_le_mgf_mul_mgf_neg hpos hneg
  rw [Function.comp_apply, slope_def_field, hφ₀, sub_zero, le_div_iff₀ ht₂]
  linarith

end ProbabilityTheory
