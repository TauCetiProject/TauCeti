/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.TemperateGrowth
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Covariance
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Basic

/-!
# The loop equations of the Gaussian ensembles in the Chebyshev basis

Let `H = gaussianEnsemble β n g` be a Gaussian ensemble with standard Gaussian coordinates `g`, and
let `φ` be a function of temperate growth of these coordinates. Writing `H = ∑ g ab E ab` with the
coordinate directions `E ab = gaussianEnsemble β n (Pi.single ab 1)`, Gaussian integration by parts
turns `E[φ tr (H p(H))]` into the expectation of `∑ ∂ab (φ tr (E ab p(H)))`. When the derivative
falls on `p(H)`, the sum over the directions splits the trace into a product of two traces, plus one
further trace for the real symmetric ensemble `β = 1`; these are the loop, or Schwinger–Dyson,
equations. When it falls on `φ`, it produces the term that governs the fluctuations of `tr p(H)`.

The equations are stated for the rescaled Chebyshev polynomials of the second kind
`Sₖ(2 cos θ) sin θ = sin (k + 1)θ`. The derivative of `Sₖ₊₁(H)` in the direction `V` is
`∑ Sᵢ(H) V Sⱼ(H)` over `i + j = k`, so the split traces are again those of the family `Sᵢ`. These
polynomials are orthonormal for the semicircle law, so for `i ≠ 0` the traces `tr Sᵢ(H)` have
vanishing leading order, and this makes the equations almost linear when `n` is large.

## Main results

* `TauCeti.Probability.integral_mul_trace_aeval_X_mul`: Gaussian integration by parts for
  `E[φ tr (H p(H))]`, with any polynomial `p`.
* `TauCeti.Probability.integral_mul_trace_gaussianEnsemble`: the first equation, for `E[φ tr H]`.
* `TauCeti.Probability.integral_mul_trace_aeval_X_mul_chebyshevS_succ`: the equation for
  `E[φ tr (H Sₖ₊₁(H))]`.

## References

* K. Johansson, *On fluctuations of eigenvalues of random Hermitian matrices*, Duke Mathematical
  Journal 91 (1998), 151–204.
* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs
  35, Springer (2017), §5.1.
-/

public section

open Finset Matrix MeasureTheory Polynomial ProbabilityTheory
open Polynomial.Chebyshev (S)

namespace TauCeti.Probability

variable {β n : ℕ}

/-- Splitting identity for the Chebyshev polynomials of a Gaussian ensemble. -/
private theorem sum_fderiv_trace_mul_aeval_chebyshevS (g : Fin n × Fin n → ℝ) (k : ℕ) :
    ∑ ab, fderiv ℝ (fun g ↦ (gaussianEnsemble β n (Pi.single ab 1) *
        aeval (gaussianEnsemble β n g) (S ℝ (k + 1 : ℕ))).trace) g (Pi.single ab 1) =
      (n : ℂ)⁻¹ * ∑ p ∈ antidiagonal k,
        ((aeval (gaussianEnsemble β n g) (S ℝ p.1)).trace *
            (aeval (gaussianEnsemble β n g) (S ℝ p.2)).trace +
          if β = 1 then (aeval (gaussianEnsemble β n g) (S ℝ p.1 * S ℝ p.2)).trace else 0) := by
  simp only [fderiv_trace_mul_aeval_chebyshevS_succ_gaussianEnsemble_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hβ
  · subst hβ
    rw [sum_trace_gaussianEnsemble_one_single_mul_mul_mul,
      (isSymm_aeval_gaussianEnsemble_one g (S ℝ p.2)).eq, map_mul]
  · rw [sum_trace_gaussianEnsemble_single_mul_mul_mul_of_ne_one hβ, add_zero]

/-- **Gaussian integration by parts for a trace.** Let `H = gaussianEnsemble β n g` be the matrix of
the ensemble with standard Gaussian coordinates `g`, let `φ` be a function of temperate growth of
the coordinates and let `E ab = gaussianEnsemble β n (Pi.single ab 1)`. Then, for every polynomial
`p`, `E[φ tr (H p(H))]` is the sum over `ab` of the expectations of `φ ∂ab tr (E ab p(H))` and of
`∂ab φ tr (E ab p(H))`, where `∂ab` is the derivative in the coordinate `ab`. -/
theorem integral_mul_trace_aeval_X_mul {φ : (Fin n × Fin n → ℝ) → ℂ}
    (hφ : φ.HasTemperateGrowth) (p : ℝ[X]) :
    ∫ g, φ g * (aeval (gaussianEnsemble β n g) (X * p)).trace
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ g, φ g * (∑ ab, fderiv ℝ (fun g ↦ (gaussianEnsemble β n (Pi.single ab 1) *
          aeval (gaussianEnsemble β n g) p).trace) g (Pi.single ab 1))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) +
        ∫ g, ∑ ab, fderiv ℝ φ g (Pi.single ab 1) *
          (gaussianEnsemble β n (Pi.single ab 1) * aeval (gaussianEnsemble β n g) p).trace
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  set F : Fin n × Fin n → (Fin n × Fin n → ℝ) → ℂ := fun ab g ↦
    (gaussianEnsemble β n (Pi.single ab 1) * aeval (gaussianEnsemble β n g) p).trace
  have hF (ab) : (F ab).HasTemperateGrowth :=
    hasTemperateGrowth_trace_mul_aeval_gaussianEnsemble _ p
  have hsum (g : Fin n × Fin n → ℝ) : φ g * (aeval (gaussianEnsemble β n g) (X * p)).trace =
      ∑ ab, g ab • (φ g * F ab g) := by
    rw [map_mul, aeval_X]
    conv_lhs => rw [gaussianEnsemble_eq_sum_smul_single β n g]
    rw [Finset.sum_mul, trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [smul_mul_assoc, trace_smul, mul_smul_comm, ← gaussianEnsemble_eq_sum_smul_single]
  have hcoord (ab) : (fun g : Fin n × Fin n → ℝ ↦ g ab).HasTemperateGrowth :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n ↦ ℝ) ab).hasTemperateGrowth
  have hd (ab) (g : Fin n × Fin n → ℝ) : fderiv ℝ (fun g ↦ φ g * F ab g) g (Pi.single ab 1) =
      φ g * fderiv ℝ (F ab) g (Pi.single ab 1) + fderiv ℝ φ g (Pi.single ab 1) * F ab g := by
    rw [fderiv_fun_mul (hφ.1.differentiable (by simp) g) ((hF ab).1.differentiable (by simp) g)]
    simp [mul_comm]
  have h₁ (ab) := ((hφ.fun_mul ((hF ab).fderiv_apply (Pi.single ab 1))).integrable_of_isGaussian
    (Measure.pi fun _ ↦ gaussianReal 0 1))
  have h₂ (ab) := (((hφ.fderiv_apply (Pi.single ab 1)).fun_mul (hF ab)).integrable_of_isGaussian
    (Measure.pi fun _ ↦ gaussianReal 0 1))
  simp only [hsum, Finset.mul_sum]
  rw [integral_finsetSum _ fun ab _ ↦
      ((hcoord ab).fun_smul (hφ.fun_mul (hF ab))).integrable_of_isGaussian _,
    integral_finsetSum _ fun ab _ ↦ h₁ ab, integral_finsetSum _ fun ab _ ↦ h₂ ab,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  have hibp := (hφ.fun_mul
    (hF ab)).integral_apply_sub_smul_eq_smul_integral_fderiv_pi_gaussianReal 0 1 ab
  simp only [Pi.zero_apply, sub_zero, Pi.one_apply, NNReal.coe_one, one_smul, hd] at hibp
  rw [hibp, integral_add (h₁ ab) (h₂ ab)]

/-- **The first loop equation of the Gaussian ensembles.** For `φ` of temperate growth and
`E ab = gaussianEnsemble β n (Pi.single ab 1)`, the expectation `E[φ tr H]` is the expectation of
the sum over `ab` of `∂φ tr (E ab)`, with `φ` differentiated in the coordinate `ab`. -/
theorem integral_mul_trace_gaussianEnsemble {φ : (Fin n × Fin n → ℝ) → ℂ}
    (hφ : φ.HasTemperateGrowth) :
    ∫ g, φ g * (gaussianEnsemble β n g).trace ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ g, ∑ ab, fderiv ℝ φ g (Pi.single ab 1) * (gaussianEnsemble β n (Pi.single ab 1)).trace
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  simpa using integral_mul_trace_aeval_X_mul (β := β) hφ 1

/-- **The loop equations of the Gaussian ensembles.** Let `H = gaussianEnsemble β n g` be the matrix
of the ensemble with standard Gaussian coordinates `g`, let `φ` be a function of temperate growth
of the coordinates and let `E ab = gaussianEnsemble β n (Pi.single ab 1)`. Then, with `tr` the
unnormalized trace, `E[φ tr (H Sₖ₊₁(H))]` is the sum of
`n⁻¹ ∑ E[φ tr Sᵢ(H) tr Sⱼ(H)]` over `i + j = k`, of the same sum with `tr (Sᵢ(H) Sⱼ(H))` when
`β = 1`, and of the terms `E[∂φ tr (E ab Sₖ₊₁(H))]` in which `φ` is differentiated in the coordinate
`ab`. -/
theorem integral_mul_trace_aeval_X_mul_chebyshevS_succ {φ : (Fin n × Fin n → ℝ) → ℂ}
    (hφ : φ.HasTemperateGrowth) (k : ℕ) :
    ∫ g, φ g * (aeval (gaussianEnsemble β n g) (X * S ℝ (k + 1 : ℕ))).trace
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ g, φ g * ((n : ℂ)⁻¹ * ∑ p ∈ antidiagonal k,
          ((aeval (gaussianEnsemble β n g) (S ℝ p.1)).trace *
              (aeval (gaussianEnsemble β n g) (S ℝ p.2)).trace +
            if β = 1 then (aeval (gaussianEnsemble β n g) (S ℝ p.1 * S ℝ p.2)).trace else 0))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) +
        ∫ g, ∑ ab, fderiv ℝ φ g (Pi.single ab 1) * (gaussianEnsemble β n (Pi.single ab 1) *
          aeval (gaussianEnsemble β n g) (S ℝ (k + 1 : ℕ))).trace
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  rw [integral_mul_trace_aeval_X_mul hφ]
  simp only [sum_fderiv_trace_mul_aeval_chebyshevS]

end TauCeti.Probability
