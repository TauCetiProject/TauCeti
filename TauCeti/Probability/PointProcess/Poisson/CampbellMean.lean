/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.RandomMeasure.Campbell

/-!
# The mean of an integral against a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`. For a real
function `f` integrable against `Λ`, the random variable `ω ↦ ∫ f d(N ω)` is integrable and its
mean is `∫ f dΛ`. No σ-finiteness of `Λ` is assumed. These are Campbell's formula in Bochner
form, `MeasureTheory.Measure.integral_intensity`, together with the identification
`IsPoissonRandomMeasure.intensity_eq` of the intensity measure of `N` with `Λ`.

## Main statements

* `TauCeti.Probability.IsPoissonRandomMeasure.integrable_integral`: `ω ↦ ∫ f d(N ω)` is
  integrable.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_integral`: `E ∫ f dN = ∫ f dΛ`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University
  Press, 2017; authors' version of 21 August 2017 (open PDF on the authors' pages).
  Proposition 2.7 (p. 13).
-/

public section

open MeasureTheory

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- For `f` integrable against the intensity `Λ`, the integral `ω ↦ ∫ f d(N ω)` against a
Poisson random measure `N` is integrable. -/
theorem IsPoissonRandomMeasure.integrable_integral (h : IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ} (hf : Integrable f Λ) : Integrable (fun ω => ∫ x, f x ∂N ω) P := by
  rw [← h.intensity_eq] at hf
  exact Measure.integrable_integral_intensity h.measurable.aemeasurable hf

/-- **Campbell's formula for the mean.** For `f` integrable against the intensity `Λ`, the mean
of the integral `∫ f dN` against a Poisson random measure `N` is `∫ f dΛ`. -/
theorem IsPoissonRandomMeasure.integral_integral (h : IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ} (hf : Integrable f Λ) : ∫ ω, ∫ x, f x ∂N ω ∂P = ∫ x, f x ∂Λ := by
  rw [← h.intensity_eq] at hf ⊢
  exact (Measure.integral_intensity h.measurable.aemeasurable hf).symm

end TauCeti.Probability
