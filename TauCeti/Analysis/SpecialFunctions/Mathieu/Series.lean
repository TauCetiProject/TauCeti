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

/-- Express `mathieuTaylorCoeff` using the ordinary-point recurrence with the Mathieu potential. -/
theorem mathieuTaylorCoeff_eq_ordinaryPointCoeff (a q z₀ w₀ w₁ : ℂ) :
    mathieuTaylorCoeff a q z₀ w₀ w₁ =
      ordinaryPointCoeff 0
        (fun k ↦ coeff k (C a - C (2 * q) * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀))
        w₀ w₁ := by rw [mathieuTaylorCoeff]

/-- The constant Mathieu coefficient is the prescribed value. -/
@[simp]
theorem mathieuTaylorCoeff_zero (a q z₀ w₀ w₁ : ℂ) : mathieuTaylorCoeff a q z₀ w₀ w₁ 0 = w₀ :=
  ordinaryPointCoeff_zero ..

/-- The linear Mathieu coefficient is the prescribed first derivative. -/
@[simp]
theorem mathieuTaylorCoeff_one (a q z₀ w₀ w₁ : ℂ) : mathieuTaylorCoeff a q z₀ w₀ w₁ 1 = w₁ :=
  ordinaryPointCoeff_one ..

/-- Split the coefficient of a product with the Mathieu potential into its constant and
cosine contributions. -/
theorem coeff_mul_mathieu_potential (a q z₀ : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    coeff n (mk c * (C a - C (2 * q) * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀)) =
      c n * a - 2 * q * coeff n (mk c * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀) := by
  simp only [mul_sub, map_sub, coeff_mul_C, coeff_mk, ← smul_eq_C_mul, mul_smul_comm,
    coeff_smul, smul_eq_mul]

/-- In degree `n`, the formal Mathieu equation determines the coefficient of degree
`n + 2` from the cosine convolution and the coefficient of degree `n`. The convolution
is written as the degree-`n` coefficient of the product of two formal power series. -/
theorem mathieuTaylorCoeff_recurrence (a q z₀ w₀ w₁ : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * ((n : ℂ) + 2) * mathieuTaylorCoeff a q z₀ w₀ w₁ (n + 2) =
      2 * q * coeff n (mk (mathieuTaylorCoeff a q z₀ w₀ w₁) *
        taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀) -
        a * mathieuTaylorCoeff a q z₀ w₀ w₁ n := by
  have h := (eq_ordinaryPointCoeff_zero_iff_coeff_mul.mp
    (mathieuTaylorCoeff_eq_ordinaryPointCoeff a q z₀ w₀ w₁)).2.2 n
  rw [coeff_mul_mathieu_potential] at h
  linear_combination h

/-- Any sequence with the given initial coefficients and satisfying the formal Mathieu
recurrence is `mathieuTaylorCoeff`. -/
theorem mathieuTaylorCoeff_unique {a q z₀ w₀ w₁ : ℂ} {c : ℕ → ℂ}
    (h₀ : c 0 = w₀) (h₁ : c 1 = w₁)
    (hrec : ∀ n : ℕ, ((n : ℂ) + 1) * ((n : ℂ) + 2) * c (n + 2) =
      2 * q * coeff n (mk c * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀) - a * c n) :
    c = mathieuTaylorCoeff a q z₀ w₀ w₁ := by
  rw [mathieuTaylorCoeff_eq_ordinaryPointCoeff]
  refine eq_ordinaryPointCoeff_zero_iff_coeff_mul.mpr ⟨h₀, h₁, fun n ↦ ?_⟩
  rw [coeff_mul_mathieu_potential]
  linear_combination hrec n

end TauCeti
