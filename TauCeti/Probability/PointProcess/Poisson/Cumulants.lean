/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF
import TauCeti.MeasureTheory.Integral.Exp.SubOne

/-!
# Cumulants of Poisson integrals

For a Poisson random measure `N` with intensity `Λ` and an essentially bounded integrable
function `f`, the cumulant generating function of `∫ f dN` is `t ↦ ∫ (exp (t f) - 1) dΛ`.
Its cumulant of order `n ≥ 1` is `∫ fⁿ dΛ`. The support of `f` may have infinite intensity
and `Λ` need not be σ-finite.

The moment-generating function is finite at every real parameter. Its logarithm gives
the cumulant generating function, whose positive-order derivatives at any parameter
are integrals of powers of `f` weighted by the exponential.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} {f : X → ℝ} {C : ℝ}

/-- The cumulant generating function of a Poisson integral at any real parameter. -/
theorem cgf_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) (t : ℝ) :
    cgf (fun ω ↦ ∫ x, f x ∂N ω) P t = ∫ x, (exp (t * f x) - 1) ∂Λ := by
  rw [cgf, h.mgf_integral hf hC, log_exp]

/-- Each positive-order derivative of the cumulant generating function weights the
corresponding power of the integrand by the exponential. -/
theorem iteratedDeriv_cgf_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) {n : ℕ} (hn : n ≠ 0) (θ : ℝ) :
    iteratedDeriv n (cgf (fun ω ↦ ∫ x, f x ∂N ω) P) θ =
      ∫ x, f x ^ n * exp (θ * f x) ∂Λ := by
  rw [funext (h.cgf_integral hf hC), hf.iteratedDeriv_integral_exp_mul_sub_one hC hn]

/-- The cumulant of order `n ≥ 1` of a Poisson integral is the integral of the `n`-th
power of its integrand against the intensity. -/
theorem iteratedDeriv_cgf_integral_zero (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv n (cgf (fun ω ↦ ∫ x, f x ∂N ω) P) 0 = ∫ x, f x ^ n ∂Λ := by
  simpa using h.iteratedDeriv_cgf_integral hf hC hn 0

end TauCeti.Probability.IsPoissonRandomMeasure
