/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Integral
import TauCeti.Analysis.LaplaceTransform.Exponential
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import TauCeti.Analysis.SpecialFunctions.Integrals.BoseEinstein
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.SinDivExp
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Binet's second integral for the digamma function

For `Re z > 0` (DLMF 5.9.15),

`ψ(z) = log z - 1/(2z) - 2 ∫₀^∞ t / ((t² + z²) (e^{2πt} - 1)) dt`,

and the integral converges absolutely, for every `z` off the imaginary axis. This is the derivative
of Binet's second formula for `log Γ`.

In the first integral `ψ(z) = log z + ∫₀^∞ (1/t - 1/(1 - e^{-t})) e^{-tz} dt` (DLMF 5.9.13,
`Complex.digamma_eq_log_add_integral`) the kernel is `-1/2` minus twice Legendre's sine integral
`∫₀^∞ sin (t s) / (e^{2πs} - 1) ds`. Exchanging the integrals leaves the Laplace transform
`s / (z² + s²)` of `t ↦ sin (s t)`.

## Main results

* `Complex.integrableOn_div_sq_add_sq_mul_exp_two_pi_mul_sub_one`: absolute convergence.
* `Complex.digamma_eq_log_sub_integral`: DLMF 5.9.15.

## References

* T. J. I’A. Bromwich, *An Introduction to the Theory of Infinite Series*, Macmillan, 1908,
  §§177 and 180 (the interchange of integrals in the proof of Binet’s second formula).
* NIST *Digital Library of Mathematical Functions*, §5.9(i), <https://dlmf.nist.gov/5.9>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §12.32.

The statement for real `z > 0` is in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Gamma/IntegralRepresentations/FrullaniAndMoments.lean` (`digamma_coth`); the proof here is for
complex `z` and exchanges one pair of integrals instead of a series of them.
-/

public section

open MeasureTheory Set
open scoped Real

namespace Complex

/-- The exchange of integrals behind Binet's second integral: the Laplace transform of Legendre's
sine integral is the integral of the Laplace transforms of the sines. -/
private theorem integrableOn_and_integral_exp_neg_mul_mul_kernel {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ t / ((t ^ 2 + z ^ 2) * (Real.exp (2 * π * t) - 1))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), exp (-(z * t)) *
        ((1 / 2 * (1 / (Real.exp t - 1) - 1 / t + 1 / 2) : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), t / ((t ^ 2 + z ^ 2) * (Real.exp (2 * π * t) - 1)) := by
  let K : ℝ → ℝ → ℂ := fun t s ↦
    exp (-(z * t)) * (Real.sin (t * s) / (Real.exp (2 * π * s) - 1) : ℝ)
  have hK : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hz).mul_prod
      (TauCeti.integrableOn_pow_div_exp_mul_sub_one le_rfl Real.two_pi_pos)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
      with ⟨t, s⟩ ⟨(ht : 0 < t), (hs : 0 < s)⟩
    have he : 0 < Real.exp (2 * π * s) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))
    have hsin : |Real.sin (t * s)| ≤ t * s := by
      simpa [abs_of_pos (mul_pos ht hs)] using Real.abs_sin_le_abs (x := t * s)
    simp only [Function.uncurry_apply_pair, K, pow_one]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos he, norm_exp]
    calc Real.exp (-(z * t)).re * (|Real.sin (t * s)| / (Real.exp (2 * π * s) - 1))
        ≤ Real.exp (-(z * t)).re * (t * s / (Real.exp (2 * π * s) - 1)) := by gcongr
      _ = _ := by simp; ring
  have hinner (s : ℝ) : ∫ t in Ioi (0 : ℝ), K t s =
      s / ((s ^ 2 + z ^ 2) * (Real.exp (2 * π * s) - 1)) := by
    have h := (TauCeti.hasLaplace_sin (s := z) (a := s) (by simpa using hz)).integral_eq
    simp only [smul_eq_mul, neg_mul] at h
    have hKs (t : ℝ) : K t s = exp (-(z * t)) * sin (s * t) * (Real.exp (2 * π * s) - 1 : ℂ)⁻¹ := by
      simp only [K]
      push_cast
      ring_nf
    simp_rw [hKs]
    rw [integral_mul_const, h, div_mul_eq_div_div, div_eq_mul_inv _ (_ - _), add_comm (z ^ 2)]
  refine ⟨hK.integral_prod_right.congr (.of_forall hinner), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hinner s, ← integral_integral_swap hK]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [K]
  rw [integral_const_mul, integral_complex_ofReal,
    Real.integral_Ioi_sin_mul_div_exp_two_pi_mul_sub_one ht.ne']

/-- For `Re z ≠ 0` the integrand `t / ((t² + z²) (e^{2πt} - 1))` of DLMF 5.9.15 is integrable on
`(0, ∞)`. On the imaginary axis it is not: `t² + z²` vanishes at `t = |z|`. -/
theorem integrableOn_div_sq_add_sq_mul_exp_two_pi_mul_sub_one {z : ℂ} (hz : z.re ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t / ((t ^ 2 + z ^ 2) * (Real.exp (2 * π * t) - 1))) (Ioi 0) := by
  rcases hz.lt_or_gt with h | h
  · simpa only [neg_sq] using
      (integrableOn_and_integral_exp_neg_mul_mul_kernel (z := -z) (by simpa using h)).1
  · exact (integrableOn_and_integral_exp_neg_mul_mul_kernel h).1

/-- **Binet's second integral for digamma** (DLMF 5.9.15): for `Re z > 0`,
`ψ(z) = log z - 1/(2z) - 2 ∫₀^∞ t / ((t² + z²) (e^{2πt} - 1)) dt`. -/
theorem digamma_eq_log_sub_integral {z : ℂ} (hz : 0 < z.re) :
    digamma z = log z - 1 / (2 * z) -
      2 * ∫ t in Ioi (0 : ℝ), t / ((t ^ 2 + z ^ 2) * (Real.exp (2 * π * t) - 1)) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ exp (-(z * t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  have hval : ∫ t in Ioi (0 : ℝ), exp (-(z * t)) = 1 / z := by
    simpa using integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  have hker := integrableOn_one_div_sub_one_div_one_sub_exp_neg_mul_exp hz
  have hsplit : ∀ t ∈ Ioi (0 : ℝ),
      ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * z) =
      -(1 / 2) * exp (-(z * t)) - 2 * (exp (-(z * t)) *
        ((1 / 2 * (1 / (Real.exp t - 1) - 1 / t + 1 / 2) : ℝ) : ℂ)) := by
    intro t (ht : 0 < t)
    have h : 1 / (1 - Real.exp (-t)) = 1 / (Real.exp t - 1) + 1 := by
      have h1 := Real.exp_sub_one_ne_zero ht.ne'
      rw [div_add_one h1, add_sub_cancel, Real.exp_sub_one_eq_one_sub_exp_neg_mul,
        div_mul_cancel_right₀ (Real.exp_pos t).ne', one_div]
    rw [h, neg_mul (t : ℂ), mul_comm (t : ℂ)]
    push_cast
    ring
  have hrest : IntegrableOn (fun t : ℝ ↦ 2 * (exp (-(z * t)) *
      ((1 / 2 * (1 / (Real.exp t - 1) - 1 / t + 1 / 2) : ℝ) : ℂ))) (Ioi 0) :=
    IntegrableOn.congr_fun ((hexp.const_mul (-(1 / 2))).sub hker)
      (fun t ht ↦ by rw [Pi.sub_apply, hsplit t ht]; ring) measurableSet_Ioi
  rw [digamma_eq_log_add_integral hz, setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_sub (hexp.const_mul _) hrest, integral_const_mul, integral_const_mul, hval,
    (integrableOn_and_integral_exp_neg_mul_mul_kernel hz).2]
  ring

end Complex
