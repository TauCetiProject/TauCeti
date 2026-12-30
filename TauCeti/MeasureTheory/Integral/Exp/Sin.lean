/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Laplace transform of sine with complex parameters

For complex `p` and `a` with `|Im a| < Re p`, the Laplace transform of `t ↦ sin (a t)` at `p` is
`a / (p² + a²)`, and the integral converges absolutely.

## Main results

* `Complex.integrableOn_cexp_neg_mul_mul_sin`: absolute convergence.
* `Complex.integral_Ioi_cexp_neg_mul_mul_sin`: the value.
-/

public section

open MeasureTheory Set

namespace Complex

/-- For `|Im a| < Re p`, the function `t ↦ e^{-pt} sin (a t)` is integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_mul_sin {p a : ℂ} (h : |a.im| < p.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-(p * t)) * sin (a * t)) (Ioi 0) := by
  have h₁ : (-p - a * I).re < 0 := by simp; linarith [abs_lt.1 h]
  have h₂ : (-p + a * I).re < 0 := by simp; linarith [abs_lt.1 h]
  refine (((integrableOn_exp_mul_complex_Ioi h₁ 0).sub
    (integrableOn_exp_mul_complex_Ioi h₂ 0)).mul_const (I / 2)).congr (.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply, sin, add_mul, neg_mul, sub_eq_add_neg, exp_add]
  ring_nf

/-- **The Laplace transform of sine**: `∫₀^∞ e^{-pt} sin (a t) dt = a / (p² + a²)` for complex `p`
and `a` with `|Im a| < Re p`. -/
theorem integral_Ioi_cexp_neg_mul_mul_sin {p a : ℂ} (h : |a.im| < p.re) :
    ∫ t in Ioi (0 : ℝ), exp (-(p * t)) * sin (a * t) = a / (p ^ 2 + a ^ 2) := by
  have h₁ : (-p - a * I).re < 0 := by simp; linarith [abs_lt.1 h]
  have h₂ : (-p + a * I).re < 0 := by simp; linarith [abs_lt.1 h]
  have h₁' : -p - a * I ≠ 0 := fun h0 ↦ by simp [h0] at h₁
  have h₂' : -p + a * I ≠ 0 := fun h0 ↦ by simp [h0] at h₂
  have hsin (t : ℝ) : exp (-(p * t)) * sin (a * t) =
      (exp ((-p - a * I) * t) - exp ((-p + a * I) * t)) * (I / 2) := by
    simp only [sin, add_mul, neg_mul, sub_eq_add_neg, exp_add]
    ring_nf
  have hsq : p ^ 2 + a ^ 2 = (-p - a * I) * (-p + a * I) := by linear_combination a ^ 2 * I_sq
  simp_rw [hsin]
  rw [integral_mul_const, integral_sub (integrableOn_exp_mul_complex_Ioi h₁ 0)
    (integrableOn_exp_mul_complex_Ioi h₂ 0), integral_exp_mul_complex_Ioi h₁,
    integral_exp_mul_complex_Ioi h₂, hsq]
  simp only [ofReal_zero, mul_zero, exp_zero]
  field_simp
  ring_nf
  rw [I_sq]
  ring

end Complex
