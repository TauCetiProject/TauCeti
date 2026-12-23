/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Cosh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Fourier.Even
import TauCeti.Analysis.Bochner.Fourier.Criterion
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Odlyzko's positivity criterion on the critical strip

For a continuous integrable real positive definite function `f`, dividing by `cosh (x / 2)`
gives a test function whose transform with kernel `exp ((s - 1/2) x)` has nonnegative real
part throughout `0 ≤ Re(s) ≤ 1`. This permits dropping every zero contribution in a lower
bound for the log discriminant, even for zeros away from the central line.

We use the Fourier positivity theorem `TauCeti.fourier_nonneg_of_isPositiveDefiniteSub`
after multiplying by the positive definite hyperbolic cosine quotient. Positive definiteness
already supplies evenness for real data. Nonnegativity of the test function itself is a
separate condition used for the prime terms.

See A. M. Odlyzko, *Bounds for discriminants and related estimates for class numbers,
regulators and zeros of zeta functions*, §2, after (2.3), p. 122.
-/

public section

open MeasureTheory Real
open scoped ComplexOrder

/-- The exponential weight after division by `cosh (b x)` preserves integrability on the
closed strip `|Re(z)| ≤ |b|`, including its boundary. -/
theorem MeasureTheory.Integrable.div_cosh_mul_exp {μ : Measure ℝ} {f : ℝ → ℝ}
    (hi : Integrable f μ) {b : ℝ} {z : ℂ} (hz : |z.re| ≤ |b|) :
    Integrable (fun x : ℝ ↦ ((f x / cosh (b * x) : ℝ) : ℂ) * Complex.exp (z * x)) μ := by
  have hm := hi.aemeasurable
  refine (hi.norm.mul_const 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hle : cosh (z.re * x) ≤ cosh (b * x) := by
    rw [cosh_le_cosh, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg x)
  rw [norm_mul, Complex.norm_exp_mul_ofReal, Complex.norm_real, norm_div,
    Real.norm_of_nonneg (cosh_pos _).le]
  calc
    _ ≤ ‖f x‖ / cosh (b * x) * (2 * cosh (b * x)) :=
      mul_le_mul_of_nonneg_left ((exp_le_two_mul_cosh _).trans (by gcongr)) (by positivity)
    _ = _ := by field_simp

namespace TauCeti.IsPositiveDefiniteSub

variable {f : ℝ → ℝ}

/-- Dividing a continuous integrable real positive definite function by `cosh (b x)`
gives a bilateral exponential transform with nonnegative real part on `|Re(z)| ≤ |b|`. -/
theorem re_integral_div_cosh_mul_exp_nonneg
    (hp : IsPositiveDefiniteSub fun x ↦ (f x : ℂ)) (hc : Continuous f) (hi : Integrable f)
    {b : ℝ} {z : ℂ} (hz : |z.re| ≤ |b|) :
    0 ≤ (∫ x : ℝ, ((f x / cosh (b * x) : ℝ) : ℂ) * Complex.exp (z * x)).re := by
  have he : Function.Even (fun x ↦ f x / cosh (b * x)) := by
    intro x
    have hf : f (-x) = f x := by simpa using hp.map_neg x
    simp only [hf, mul_neg, cosh_neg]
  rw [← Complex.zero_le_real, he.re_integral_mul_exp_eq_fourier_mul_cosh
    (hi.div_cosh_mul_exp hz)]
  refine fourier_nonneg_of_isPositiveDefiniteSub ?_ ?_ _
  · exact ((hc.div (by fun_prop) (fun _ ↦ (cosh_pos _).ne')).mul (by fun_prop)).ofReal
  · simpa only [div_mul_eq_mul_div, mul_div_assoc, Complex.ofReal_mul] using
      hp.mul (isPositiveDefiniteSub_cosh_mul_div_cosh_mul_iff.mpr hz)

/-- **Odlyzko's strip criterion** in the normalization of the discriminant explicit formula.
The transform of `f(x)/cosh(x/2)` has nonnegative real part on the closed critical strip. -/
theorem re_integral_div_cosh_mul_exp_nonneg_of_re_mem_Icc
    (hp : IsPositiveDefiniteSub fun x ↦ (f x : ℂ)) (hc : Continuous f) (hi : Integrable f)
    {s : ℂ} (hs : s.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∫ x : ℝ, ((f x / cosh (x / 2) : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * x)).re := by
  have hz : |(s - 1 / 2).re| ≤ |(1 / 2 : ℝ)| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_le]
    norm_num
    constructor <;> linarith [hs.1, hs.2]
  simpa only [one_div, inv_mul_eq_div] using hp.re_integral_div_cosh_mul_exp_nonneg hc hi hz

end TauCeti.IsPositiveDefiniteSub
