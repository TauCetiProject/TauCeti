/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Analysis.Bochner.Fourier.Convention

/-!
# The Lorentzian as a Fourier transform

For `c > 0` the centered Laplace law of scale `1/(2πc)` has density `πc exp(-2πc |t|)`.
In the `fourierAtom` convention its transform is the normalized Lorentzian of width `c`.
The scale compensates for the factor `-2π` relating the frequency to the argument
of `MeasureTheory.charFun` in `TauCeti.Probability.charFun_laplaceMeasure`.
-/

public section

open MeasureTheory
open scoped Real

namespace TauCeti.Probability

/-- The Fourier transform of the centered Laplace law at scale `1/(2πc)`.
The normalization gives value one at zero and half that value at frequency `c`. -/
theorem integral_fourierAtom_laplaceMeasure_zero_loc {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∫ t, fourierAtom x t ∂laplaceMeasure 0 (2 * π * c)⁻¹) =
      ((c ^ 2 / (c ^ 2 + x ^ 2) : ℝ) : ℂ) := by
  rw [integral_fourierAtom_eq_charFun_neg_two_pi_smul,
    charFun_laplaceMeasure (by positivity), smul_eq_mul]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_inj]
  have hr : (2 * π * c)⁻¹ ^ 2 * (-2 * π * x) ^ 2 = x ^ 2 / c ^ 2 := by
    field_simp
  rw [hr, one_add_div (pow_ne_zero 2 hc.ne'), one_div, inv_div]

example {c : ℝ} (hc : 0 < c) :
    (∫ t, fourierAtom (0 : ℝ) t ∂laplaceMeasure 0 (2 * π * c)⁻¹) = 1 := by
  rw [integral_fourierAtom_laplaceMeasure_zero_loc hc]
  simp [hc.ne']

example {c : ℝ} (hc : 0 < c) :
    (∫ t, fourierAtom c t ∂laplaceMeasure 0 (2 * π * c)⁻¹) = 1 / 2 := by
  rw [integral_fourierAtom_laplaceMeasure_zero_loc hc]
  rw [← two_mul, div_mul_cancel_right₀ (pow_ne_zero 2 hc.ne'), one_div]
  norm_num

end TauCeti.Probability
