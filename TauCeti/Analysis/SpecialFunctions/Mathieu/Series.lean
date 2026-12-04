/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.ODE.Complex.OrdinaryPoint

/-!
# Formal Taylor coefficients of the Mathieu equation

For the equation `w'' + (a − 2q cos(2z))w = 0` (DLMF 28.2.1),
`TauCeti.mathieuTaylorCoeff` constructs the formal Taylor coefficients at an arbitrary
complex center `z₀` using `ordinaryPointCoeff` and the coefficients of `taylorSeries`
for the cosine term. The initial data and coefficient recurrence characterize the sequence;
no convergence is asserted here.
-/

public section

open PowerSeries

namespace TauCeti

/-- The coefficient of `(z - z₀)^n` in the formal solution of the Mathieu equation with
parameters `a, q` and initial values `w(z₀) = w₀`, `w′(z₀) = w₁`. -/
noncomputable def mathieuTaylorCoeff (a q z₀ w₀ w₁ : ℂ) : ℕ → ℂ :=
  ordinaryPointCoeff 0
    (fun k ↦ coeff k (C a - C (2 * q) * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀))
    w₀ w₁

/-- The coefficients of degrees zero and one are the prescribed value and first derivative. -/
@[simp]
theorem mathieuTaylorCoeff_initial (a q z₀ w₀ w₁ : ℂ) :
    mathieuTaylorCoeff a q z₀ w₀ w₁ 0 = w₀ ∧ mathieuTaylorCoeff a q z₀ w₀ w₁ 1 = w₁ := by
  exact ⟨ordinaryPointCoeff_zero .., ordinaryPointCoeff_one ..⟩

/-- In degree `n`, the formal Mathieu equation determines the coefficient of degree
`n + 2` from the cosine convolution and the coefficient of degree `n`. The convolution
is written as the degree-`n` coefficient of the product of two formal power series. -/
theorem mathieuTaylorCoeff_recurrence (a q z₀ w₀ w₁ : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * ((n : ℂ) + 2) * mathieuTaylorCoeff a q z₀ w₀ w₁ (n + 2) =
      2 * q * coeff n (mk (mathieuTaylorCoeff a q z₀ w₀ w₁) *
        taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀) -
        a * mathieuTaylorCoeff a q z₀ w₀ w₁ n := by
  have h : ((n : ℂ) + 2) * ((n : ℂ) + 1) * mathieuTaylorCoeff a q z₀ w₀ w₁ (n + 2) =
      -coeff n (mk (mathieuTaylorCoeff a q z₀ w₀ w₁) *
        (C a - C (2 * q) * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀)) := by
    simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk,
      mul_comm (mathieuTaylorCoeff a q z₀ w₀ w₁ _)]
    have h := mul_ordinaryPointCoeff_add_two 0
      (fun k ↦ coeff k (C a - C (2 * q) * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀))
      w₀ w₁ n
    simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add] at h
    exact h
  -- Separate the constant and cosine contributions to the product coefficient.
  rw [mul_sub, mul_left_comm _ (C (2 * q)), map_sub, coeff_mul_C, coeff_C_mul, coeff_mk] at h
  rwa [neg_sub, mul_comm ((n : ℂ) + 2), mul_comm _ a] at h

/-- Any sequence with the given initial coefficients and satisfying the formal Mathieu
recurrence is `mathieuTaylorCoeff`. -/
theorem mathieuTaylorCoeff_unique {a q z₀ w₀ w₁ : ℂ} {c : ℕ → ℂ}
    (h₀ : c 0 = w₀) (h₁ : c 1 = w₁)
    (hrec : ∀ n : ℕ, ((n : ℂ) + 1) * ((n : ℂ) + 2) * c (n + 2) =
      2 * q * coeff n (mk c * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀) - a * c n) :
    c = mathieuTaylorCoeff a q z₀ w₀ w₁ := by
  refine eq_ordinaryPointCoeff_iff.mpr ⟨h₀, h₁, fun n ↦ ?_⟩
  have h : ((n : ℂ) + 2) * ((n : ℂ) + 1) * c (n + 2) +
      coeff n (mk c * (C a - C (2 * q) * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀)) =
      0 := by
    -- Expand the potential coefficient so the assumed recurrence cancels the two terms.
    rw [mul_sub, mul_left_comm _ (C (2 * q)), map_sub, coeff_mul_C, coeff_C_mul, coeff_mk]
    rw [mul_comm ((n : ℂ) + 2), hrec n, mul_comm (c n) a, sub_add_sub_cancel, sub_self]
  simpa only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk,
    Pi.zero_apply, mul_zero, zero_mul, zero_add, mul_comm (c _)] using h

end TauCeti
