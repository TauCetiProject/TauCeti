/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Equation
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Schlafli
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral

/-!
# The Laplace integral of `K_ν` on the cut plane

For `Re ν > -1/2` and `z` in the slit plane,

`K_ν(z) = (π/(2z))^{1/2} (e^{-z}/Γ(ν + 1/2)) ∫₀^∞ e^{-t} t^{ν - 1/2} (1 + t/(2z))^{ν - 1/2} dt`.

This is DLMF 10.32.8, `K_ν(z) = (√π (z/2)^ν/Γ(ν + 1/2)) ∫₁^∞ e^{-zr} (r² - 1)^{ν - 1/2} dr`, after
the substitution `r = 1 + t/z`. The integral over `(1, ∞)` converges only for `Re z > 0`, whereas
the integral over `t` converges on the whole slit plane. In particular it represents `K_ν` on the
imaginary axis, hence the Hankel functions on the positive real axis. It displays the factor
`(π/(2z))^{1/2} e^{-z}` that governs `K_ν(z)` for large `z`; the remaining factor tends to `1`.

On the positive axis the formula is the Laplace form of Macdonald's integral
(`Complex.integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_two_add`), and both sides are
holomorphic on the slit plane.

## Main results

* `Complex.besselK_eq_integral_one_add_div`: the formula above.

## References

* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §6.15 (4).
* *NIST Digital Library of Mathematical Functions*, 10.32.8, <https://dlmf.nist.gov/10.32.E8>.
-/

public section

open MeasureTheory Set
open scoped Real

namespace Complex

/-- The factor `2` in the kernel: `∫ e^{-t} t^α (2 + t/z)^α dt = 2^α ∫ e^{-t} t^α (1 + t/(2z))^α dt`
over `(0, ∞)`. -/
private theorem integral_two_add_div_cpow (α z : ℂ) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ α * (2 + (t : ℂ) / z) ^ α =
      2 ^ α * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ α * (1 + (t : ℂ) / (2 * z)) ^ α := by
  rw [← integral_const_mul]
  congr 1 with t
  have h : 2 + (t : ℂ) / z = ((2 : ℝ) : ℂ) * (1 + (t : ℂ) / (2 * z)) := by
    push_cast
    rw [mul_add, mul_one, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [h, ofReal_mul_cpow zero_le_two, ofReal_ofNat]
  ring

/-- `(x/2)^{-ν} 2^{-2ν} √π x^{ν - 1/2} 2^{ν - 1/2} = (π/(2x))^{1/2}` for `x > 0`: the constants of
the Laplace form on the positive axis. -/
private theorem cpow_constants (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) / 2) ^ (-ν) / 2 * (2 ^ (1 - 2 * ν) * √π * (x : ℂ) ^ (ν - 1 / 2) * 2 ^ (ν - 1 / 2)) =
      (π / (2 * x)) ^ (1 / 2 : ℂ) := by
  have hc {y : ℝ} (hy : 0 < y) (w : ℂ) : (y : ℂ) ^ w = cexp (Real.log y * w) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hy.ne'), ofReal_log hy.le]
  have h2 (w : ℂ) : (2 : ℂ) ^ w = cexp (Real.log 2 * w) := by simpa using hc two_pos w
  have hhalf : (2 : ℂ)⁻¹ = cexp (-(Real.log 2 : ℂ)) := by
    rw [exp_neg, ← ofReal_exp, Real.exp_log two_pos, ofReal_ofNat]
  have hsqrt : (√π : ℂ) = cexp (Real.log π * (1 / 2)) := by
    rw [← hc Real.pi_pos, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (π : ℂ) / (2 * x) = ((π / (2 * x) : ℝ) : ℂ) by push_cast; rfl, div_eq_mul_inv _ (2 : ℂ),
    hc (by positivity), hc hx, hc (by positivity), h2, h2, hhalf, hsqrt,
    Real.log_div hx.ne' two_ne_zero, Real.log_div Real.pi_ne_zero (by positivity),
    Real.log_mul two_ne_zero hx.ne']
  simp only [← exp_add]
  congr 1
  push_cast
  ring

/-- **The Laplace integral of `K_ν`** (DLMF 10.32.8, after the substitution `r = 1 + t/z`). For
`Re ν > -1/2` and `z` in the slit plane, `K_ν(z) = (π/(2z))^{1/2} (e^{-z}/Γ(ν + 1/2))
∫₀^∞ e^{-t} t^{ν - 1/2} (1 + t/(2z))^{ν - 1/2} dt`. -/
theorem besselK_eq_integral_one_add_div {ν z : ℂ} (hν : -(1 / 2) < ν.re) (hz : z ∈ slitPlane) :
    besselK ν z = (π / (2 * z)) ^ (1 / 2 : ℂ) * cexp (-z) / Gamma (ν + 1 / 2) *
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (ν - 1 / 2) *
        (1 + (t : ℂ) / (2 * z)) ^ (ν - 1 / 2) := by
  set L : ℂ → ℂ := fun w ↦ ∫ t in Ioi (0 : ℝ),
    (Real.exp (-t) : ℂ) * (t : ℂ) ^ (ν - 1 / 2) * (2 + (t : ℂ) / w) ^ (ν - 1 / 2)
  have hslit {w : ℂ} (hw : w ∈ slitPlane) : (π : ℂ) / (2 * w) ∈ slitPlane := by
    have h := TauCeti.ofReal_div_mem_slitPlane (by positivity : 0 < π / 2) hw
    rwa [ofReal_div, ofReal_ofNat, div_div] at h
  have hL : AnalyticOnNhd ℂ L slitPlane :=
    analyticOnNhd_integral_exp_neg_mul_cpow_mul_two_add_div_cpow_Ioi hν
  have hg : AnalyticOnNhd ℂ (fun w ↦ (π / (2 * w)) ^ (1 / 2 : ℂ) * cexp (-w) / Gamma (ν + 1 / 2) *
      (2 ^ (-(ν - 1 / 2)) * L w)) slitPlane := fun w hw ↦
    ((((analyticAt_const.div (analyticAt_const.mul analyticAt_id)
      (mul_ne_zero two_ne_zero (slitPlane_ne_zero hw))).cpow analyticAt_const (hslit hw)).mul
        analyticAt_id.neg.cexp).div_const).mul (analyticAt_const.mul (hL w hw))
  have hcancel : (2 : ℂ) ^ (-(ν - 1 / 2)) * 2 ^ (ν - 1 / 2) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, neg_add_cancel, cpow_zero]
  have heq := (analyticOnNhd_besselK ν).eqOn_slitPlane_of_ofReal_pos_eq hg (fun x hx ↦ ?_) hz
  · simp only [heq, L, integral_two_add_div_cpow, ← mul_assoc, hcancel, one_mul]
  · rw [besselK_ofReal_eq_positiveAxisBesselK ν hx, positiveAxisBesselK_eq_cpow_mul_integral ν hx,
      integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_two_add hν hx, ← cpow_constants ν hx,
      ofReal_exp, ofReal_neg]
    linear_combination (-(((x : ℂ) / 2) ^ (-ν) / 2 * (2 ^ (1 - 2 * ν) * √π *
      (x : ℂ) ^ (ν - 1 / 2)) * cexp (-x) / Gamma (ν + 1 / 2) * L x)) * hcancel

end Complex
