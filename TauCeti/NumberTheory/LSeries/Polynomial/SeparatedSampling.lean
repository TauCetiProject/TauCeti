/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Deriv
public import TauCeti.Analysis.Sobolev.Poincare.SeparatedSampling
import TauCeti.NumberTheory.LSeries.Deriv

/-!
# Dirichlet polynomials at separated ordinates

A square-integral estimate for a Dirichlet polynomial and for the polynomial with
logarithmically weighted coefficients controls the sum of squares at separated ordinates.
This is the discrete mean-value step of the large-sieve method for zero density; see
H. L. Montgomery, *Topics in Multiplicative Number Theory*, Chapter 7.
-/

public section

open Complex MeasureTheory Set

namespace LSeries

/-- A discrete mean-square bound for a Dirichlet polynomial on a vertical segment. The
continuous means use the same polynomial and its logarithmically weighted version, with the
segment extended by one separation length at the upper end. -/
theorem sum_norm_sq_sum_term_le_integral_of_separated {ι : Type*} (s : Finset ℕ) (f : ℕ → ℂ)
    (z : ℂ) (v : Finset ι) (x : ι → ℝ) {a b δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i ∈ v, x i ∈ Icc a b)
    (hsep : ∀ i ∈ v, ∀ j ∈ v, i ≠ j → δ ≤ |x i - x j|) :
    ∑ i ∈ v, ‖∑ n ∈ s, term f (z + x i * I) n‖ ^ 2 ≤
      (2 / δ) * (∫ t in Icc a (b + δ), ‖∑ n ∈ s, term f (z + t * I) n‖ ^ 2) +
        (2 * δ) * (∫ t in Icc a (b + δ), ‖∑ n ∈ s, term (logMul f) (z + t * I) n‖ ^ 2) := by
  have hD (t : ℝ) := hasDerivAt_sum_term_vertical s f z t
  have hd : Differentiable ℝ (fun t : ℝ ↦ ∑ n ∈ s, term f (z + t * I) n) :=
    fun t ↦ (hD t).differentiableAt
  have hc : Continuous (fun t : ℝ ↦ ∑ n ∈ s, term (logMul f) (z + t * I) n) :=
    Differentiable.continuous fun t ↦
      (hasDerivAt_sum_term_vertical s (logMul f) z t).differentiableAt
  have hC : ContDiff ℝ 1 (fun t : ℝ ↦ ∑ n ∈ s, term f (z + t * I) n) := by
    rw [contDiff_one_iff_deriv, funext fun t ↦ (hD t).deriv]
    exact ⟨hd, hc.const_mul (-I)⟩
  have h := v.sum_norm_sq_le_integral_of_separated x hδ hx hsep hC.contDiffOn
  simpa only [(hD _).deriv, norm_mul, norm_neg, norm_I, one_mul] using h

end LSeries
