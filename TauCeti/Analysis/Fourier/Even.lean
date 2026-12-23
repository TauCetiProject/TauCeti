/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier representation of the real part of a bilateral Laplace integral

For real even data the real part of the exponential transform on a vertical line is the
Fourier transform of a hyperbolic cosine multiple of the data. The frequency is divided
by `2π` to account for the normalization of the Fourier transform. This allows positivity
criteria on a whole strip to be deduced from positive definiteness on the real line.
-/

public section

open MeasureTheory Real
open scoped ComplexConjugate FourierTransform

namespace Function.Even

/-- For a real even function, the real part of its exponential integral at `z` is the
Fourier transform at `Im(z)/(2π)` of the function weighted by `cosh (Re(z) x)`. -/
theorem re_integral_mul_exp_eq_fourier_mul_cosh {f : ℝ → ℝ} (he : Function.Even f)
    {z : ℂ} (hi : Integrable fun x : ℝ ↦ (f x : ℂ) * Complex.exp (z * x)) :
    ((∫ x : ℝ, (f x : ℂ) * Complex.exp (z * x)).re : ℂ) =
      𝓕 (fun x : ℝ ↦ ((f x * cosh (z.re * x) : ℝ) : ℂ)) (z.im / (2 * π)) := by
  let g (x : ℝ) := (f x : ℂ) * Complex.exp (z * x)
  have hc : Integrable fun x ↦ conj (g x) :=
    Complex.conjCLE.toContinuousLinearEquiv.integrable_comp_iff.mpr hi
  -- Average the reflected integral with the conjugate integral.
  rw [Complex.re_eq_add_conj, ← integral_conj, ← integral_neg_eq_self,
    ← integral_add hi.comp_neg hc, ← integral_div, fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hphase : -2 * π * x * (z.im / (2 * π)) = -(z.im * x) := by
    field_simp
  dsimp only [g]
  simp only [he x, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hphase,
    smul_eq_mul, cosh_eq]
  push_cast
  have h₁ : z * -(x : ℂ) = -(z.im * (x : ℂ)) * Complex.I + -(z.re * (x : ℂ)) := by
    linear_combination -(x : ℂ) * (Complex.re_add_im z).symm
  have h₂ : conj z * x = -(z.im * (x : ℂ)) * Complex.I + z.re * (x : ℂ) := by
    have hz := Complex.re_add_im (conj z)
    rw [Complex.conj_re, Complex.conj_im, Complex.ofReal_neg] at hz
    linear_combination -(x : ℂ) * hz
  rw [h₁, h₂, Complex.exp_add, Complex.exp_add]
  ring

end Function.Even
