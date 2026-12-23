/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.CosineSine
public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi

/-!
# The Hankel transforms of orders `∓1/2`

The Bessel functions of orders `∓1/2` are elementary: `J_{−1/2}(x) = (2/(πx))^{1/2} cos x` and
`J_{1/2}(x) = (2/(πx))^{1/2} sin x` for `x ≥ 0`. Hence the Hankel transforms of these orders are,
after the substitution `g = r^{−1/2} f`, the Fourier cosine and sine transforms on the half-line:
for `k ≥ 0`,

`H_{−1/2}(r^{−1/2} f)(k) = (2/(πk))^{1/2} · fourierCos f (k/(2π)) / 2` and
`H_{1/2}(r^{−1/2} f)(k) = (2/(πk))^{1/2} · fourierSin f (k/(2π)) / 2`.

The identities hold with no integrability hypothesis: the two integrands differ by the factor
`(2/(πk))^{1/2}`, so for `k > 0` they are integrable together and the two sides are junk values
together, and at `k = 0` both sides vanish. They are the bridge through which the `L²` theory of the
Hankel transform yields the cosine and sine transforms on `L²(0, ∞)`.

## Main results

* `TauCeti.hankelTransform_neg_one_half`: the order `−1/2` and the cosine transform.
* `TauCeti.hankelTransform_one_half`: the order `1/2` and the sine transform.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, §5-2, p. 299.
* *NIST Digital Library of Mathematical Functions*, 10.16.1, <https://dlmf.nist.gov/10.16>.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-- The common pointwise step: at `r > 0` and `k ≥ 0`, with `J = (2/(πkr))^{1/2} φ(kr)` for an
elementary `φ`, the Hankel integrand of `r^{−1/2} f` is `(2/(πk))^{1/2} φ(kr) f(r)`. -/
private theorem inv_sqrt_mul_mul_two_div_pi_mul_cpow_mul {k r : ℝ} (hk : 0 ≤ k) (hr : 0 < r)
    (f : ℝ → ℂ) (c : ℂ) :
    (√r : ℂ)⁻¹ * f r * ((2 / (π * ((k : ℂ) * r))) ^ (1 / 2 : ℂ) * c) * r =
      (√(2 / (π * k)) : ℝ) * (c * f r) := by
  have hs : (√r : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hr' : (r : ℂ) = √r * √r := by rw [← ofReal_mul, Real.mul_self_sqrt hr.le]
  rw [← ofReal_mul, two_div_pi_mul_ofReal_cpow_one_half (mul_nonneg hk hr.le),
    show 2 / (π * (k * r)) = 2 / (π * k) / r by ring, Real.sqrt_div' _ hr.le, ofReal_div, hr']
  field_simp

/-- The argument `k r` of the kernel is not on the cut of the closed forms for `k ≥ 0`, `r > 0`. -/
private theorem arg_ofReal_mul_ofReal_ne_pi {k r : ℝ} (hk : 0 ≤ k) (hr : 0 < r) :
    arg ((k : ℂ) * r) ≠ π := by
  rw [← ofReal_mul, arg_ofReal_of_nonneg (mul_nonneg hk hr.le)]
  exact Real.pi_ne_zero.symm

/-- The phase `2π r (k/(2π))` of the cosine and sine transforms at `k/(2π)` is `k r`. -/
private theorem two_mul_pi_mul_mul_div_two_mul_pi (k r : ℝ) :
    2 * π * r * (k / (2 * π)) = k * r := by
  field_simp

/-- **The Hankel transform of order `−1/2`** is the cosine transform: for `k ≥ 0`,
`H_{−1/2}(r^{−1/2} f)(k) = (2/(πk))^{1/2} · fourierCos f (k/(2π)) / 2`. -/
theorem hankelTransform_neg_one_half (f : ℝ → ℂ) {k : ℝ} (hk : 0 ≤ k) :
    hankelTransform (-(1 / 2)) (fun r ↦ (√r : ℂ)⁻¹ * f r) k =
      (√(2 / (π * k)) : ℝ) * fourierCos f (k / (2 * π)) / 2 := by
  rw [hankelTransform_def, fourierCos_def, mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [besselJ_neg_one_half (arg_ofReal_mul_ofReal_ne_pi hk hr),
    inv_sqrt_mul_mul_two_div_pi_mul_cpow_mul hk hr, two_mul_pi_mul_mul_div_two_mul_pi,
    ← ofReal_mul, ofReal_cos]

/-- **The Hankel transform of order `1/2`** is the sine transform: for `k ≥ 0`,
`H_{1/2}(r^{−1/2} f)(k) = (2/(πk))^{1/2} · fourierSin f (k/(2π)) / 2`. -/
theorem hankelTransform_one_half (f : ℝ → ℂ) {k : ℝ} (hk : 0 ≤ k) :
    hankelTransform (1 / 2) (fun r ↦ (√r : ℂ)⁻¹ * f r) k =
      (√(2 / (π * k)) : ℝ) * fourierSin f (k / (2 * π)) / 2 := by
  rw [hankelTransform_def, fourierSin_def, mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [besselJ_one_half (arg_ofReal_mul_ofReal_ne_pi hk hr),
    inv_sqrt_mul_mul_two_div_pi_mul_cpow_mul hk hr, two_mul_pi_mul_mul_div_two_mul_pi,
    ← ofReal_mul, ofReal_sin]

end TauCeti
