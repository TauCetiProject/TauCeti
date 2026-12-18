/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.Fourier.Stieltjes
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Fourier–Stieltjes transforms of Hermite polynomials times the normal density

Let `φ = gaussianPDFReal 0 1` be the standard normal density and `Heₖ = Polynomial.hermite k` the
probabilists' Hermite polynomials. Since `Heₖ₊₁ = X Heₖ - Heₖ'` and `φ' = -X φ`, the signed
densities `Heₖ φ` satisfy `(Heₖ φ)' = -Heₖ₊₁ φ`, that is `Heₖ φ = (-d/dx)ᵏ φ`. The transform of a
derivative is `-(i t)` times the transform, so

`∫ exp (i t x) Heₖ(x) φ(x) dx = (i t)ᵏ exp (-t²/2)`.

By linearity, a finite combination `∑ₖ cₖ Heₖ φ` has transform `q(i t) exp (-t²/2)` for the
polynomial `q = ∑ₖ cₖ Xᵏ`, and its total mass is the constant coefficient of `q`. These are the
signed densities whose transforms appear in Edgeworth expansions of distribution functions of
standardized sums, where `q` is a polynomial in the cumulants.

## Main results

* `TauCeti.fourierStieltjes_gaussianPDFReal`: the transform of a normal density is the
  characteristic function `exp (i μ t - v t²/2)` of the normal law.
* `TauCeti.hasDerivAt_hermite_mul_gaussianPDFReal`: `(Heₖ φ)' = -Heₖ₊₁ φ`.
* `TauCeti.integrable_hermite_mul_gaussianPDFReal`: each `Heₖ φ` is integrable.
* `TauCeti.fourierStieltjes_hermite_mul_gaussianPDFReal`: the transform of `Heₖ φ` is
  `(i t)ᵏ exp (-t²/2)`.
* `TauCeti.fourierStieltjes_sum_hermite_mul_gaussianPDFReal` and
  `TauCeti.fourierStieltjes_hermiteSum_mul_gaussianPDFReal`: the transform of a finite combination
  of the `Heₖ φ`.
* `TauCeti.integral_hermiteSum_mul_gaussianPDFReal`: its total mass is the constant coefficient.

## References

* P. Hall, *The Bootstrap and Edgeworth Expansion*, Springer, 1992, §2.2.
* R. N. Bhattacharya and R. Ranga Rao, *Normal Approximation and Asymptotic Expansions*,
  Wiley, 1976.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Complex
open scoped NNReal

namespace TauCeti

/-- The Fourier–Stieltjes transform of the normal density of positive variance is the
characteristic function of the normal law. -/
theorem fourierStieltjes_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    fourierStieltjes (gaussianPDFReal μ v) t = cexp (t * μ * I - v * t ^ 2 / 2) := by
  rw [← charFun_gaussianReal, gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def]
  exact (charFun_withDensity_eq_fourierStieltjes (measurable_gaussianPDFReal μ v).aemeasurable
    (ae_of_all _ (gaussianPDFReal_nonneg μ v)) t).symm

/-- The probabilists' Hermite polynomials times the standard normal density satisfy
`(Heₖ φ)' = -Heₖ₊₁ φ`, so that `Heₖ φ = (-d/dx)ᵏ φ`. -/
theorem hasDerivAt_hermite_mul_gaussianPDFReal (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x ↦ aeval x (hermite k) * gaussianPDFReal 0 1 x)
      (-(aeval x (hermite (k + 1)) * gaussianPDFReal 0 1 x)) x := by
  convert (Polynomial.hasDerivAt_aeval (hermite k) x).mul
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x) using 1
  simp only [hermite_succ, map_sub, map_mul, aeval_X, NNReal.coe_one, sub_zero, div_one]
  ring

/-- The signed density `Heₖ φ`, for the standard normal density `φ`, is integrable. -/
theorem integrable_hermite_mul_gaussianPDFReal (k : ℕ) :
    Integrable fun x ↦ aeval x (hermite k) * gaussianPDFReal 0 1 x := by
  simpa only [aeval_def, eval₂_eq_eval_map] using
    integrable_eval_mul_gaussianPDFReal 0 1 ((hermite k).map (algebraMap ℤ ℝ))

/-- **The Hermite rule.** The Fourier–Stieltjes transform of `Heₖ φ`, for the standard normal
density `φ`, is `(i t)ᵏ exp (-t²/2)`. -/
theorem fourierStieltjes_hermite_mul_gaussianPDFReal (k : ℕ) (t : ℝ) :
    fourierStieltjes (fun x ↦ aeval x (hermite k) * gaussianPDFReal 0 1 x) t =
      (t * I) ^ k * cexp (-(t : ℂ) ^ 2 / 2) := by
  induction k with
  | zero =>
    simp only [hermite_zero, map_one, one_mul, pow_zero]
    rw [fourierStieltjes_gaussianPDFReal 0 one_ne_zero t]
    congr 1
    push_cast
    ring
  | succ k ih =>
    have hd := hasDerivAt_hermite_mul_gaussianPDFReal k
    have hderiv : deriv (fun x ↦ aeval x (hermite k) * gaussianPDFReal 0 1 x) =
        -fun x ↦ aeval x (hermite (k + 1)) * gaussianPDFReal 0 1 x :=
      funext fun x ↦ (hd x).deriv
    have h := fourierStieltjes_deriv (integrable_hermite_mul_gaussianPDFReal k)
      (fun x ↦ (hd x).differentiableAt)
      (hderiv ▸ (integrable_hermite_mul_gaussianPDFReal (k + 1)).neg) t
    rw [hderiv, fourierStieltjes_neg, ih] at h
    linear_combination -h

/-- The Fourier–Stieltjes transform of a finite combination `∑ₖ cₖ Heₖ φ` is `q(i t) exp (-t²/2)`
for the polynomial `q = ∑ₖ cₖ Xᵏ`. -/
theorem fourierStieltjes_sum_hermite_mul_gaussianPDFReal (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) :
    fourierStieltjes (fun x ↦ (∑ k ∈ s, c k * aeval x (hermite k)) * gaussianPDFReal 0 1 x) t =
      (∑ k ∈ s, c k * (t * I) ^ k) * cexp (-(t : ℂ) ^ 2 / 2) := by
  have hfun : (fun x ↦ (∑ k ∈ s, c k * aeval x (hermite k)) * gaussianPDFReal 0 1 x) =
      ∑ k ∈ s, c k • fun x ↦ aeval x (hermite k) * gaussianPDFReal 0 1 x := by
    ext x
    simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfun, fourierStieltjes_sum s fun k _ ↦ (integrable_hermite_mul_gaussianPDFReal k).smul (c k)]
  simp only [fourierStieltjes_smul, fourierStieltjes_hermite_mul_gaussianPDFReal, Finset.sum_mul,
    mul_assoc]

/-- The Fourier–Stieltjes transform of `(∑ₖ qₖ Heₖ) φ`, the signed density obtained from a
polynomial `q = ∑ₖ qₖ Xᵏ` by replacing each `Xᵏ` with `Heₖ`, is `q(i t) exp (-t²/2)`. -/
theorem fourierStieltjes_hermiteSum_mul_gaussianPDFReal (q : ℝ[X]) (t : ℝ) :
    fourierStieltjes (fun x ↦ (q.sum fun k a ↦ a * aeval x (hermite k)) * gaussianPDFReal 0 1 x)
      t = aeval (t * I) q * cexp (-(t : ℂ) ^ 2 / 2) := by
  simp only [Polynomial.sum_def]
  rw [fourierStieltjes_sum_hermite_mul_gaussianPDFReal, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  simp only [Complex.coe_algebraMap]

/-- The total mass of `(∑ₖ qₖ Heₖ) φ` is the constant coefficient `q₀`: only `He₀ φ = φ` has
nonzero mass. -/
theorem integral_hermiteSum_mul_gaussianPDFReal (q : ℝ[X]) :
    ∫ x, (q.sum fun k a ↦ a * aeval x (hermite k)) * gaussianPDFReal 0 1 x = q.coeff 0 := by
  have h := fourierStieltjes_hermiteSum_mul_gaussianPDFReal q 0
  rw [fourierStieltjes_apply_zero] at h
  simpa [← coeff_zero_eq_aeval_zero'] using h

end TauCeti
