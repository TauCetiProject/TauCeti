/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Exp.Compensated
import TauCeti.Probability.PointProcess.Poisson.CharacteristicFunctional

/-!
# The Gaussian limit of Poisson integrals at high intensity

Let `Nᵢ` be Poisson random measures with intensities `rᵢ Λ`, where `rᵢ → ∞`, and let `f` be real,
integrable and square integrable against `Λ`. The integral `∫ f dNᵢ` has mean `rᵢ ∫ f dΛ` and
variance `rᵢ ∫ f² dΛ`, and the standardised integrals are asymptotically Gaussian:

`𝔼 exp (i (∫ f dNᵢ - rᵢ ∫ f dΛ) / √rᵢ) → exp (-(∫ f² dΛ) / 2)`.

The right-hand side is the characteristic function at `1` of the centred normal law of variance
`∫ f² dΛ`; the limit at a frequency `u` is the statement for `u f`. No σ-finiteness of `Λ` is
needed, and the `Nᵢ` may live on different probability spaces. The limit of the exponents,
`r ∫ (exp (i f / √r) - 1 - i f / √r) dΛ → -(∫ f² dΛ) / 2`, is
`TauCeti.MeasureTheory.tendsto_integral_cexp_div_sqrt_sub_one_sub`.

## Main results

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
    ((TauCeti.MeasureTheory.tendsto_integral_cexp_div_sqrt_sub_one_sub hf₂).comp hr)).congr
      fun i ↦ ?_
  have hfi : Integrable (fun x ↦ f x / √(r i)) (r i • Λ) :=
    (hf.div_const _).smul_measure_nnreal
  rw [Function.comp_apply, Function.comp_apply,
    ← (h i).integral_cexp_integral_sub_integral hfi]
  simp only [integral_div, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, sub_div,
    mul_div_assoc]

end TauCeti.Probability
