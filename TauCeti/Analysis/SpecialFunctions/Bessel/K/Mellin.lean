/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.RateFamily
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Bessel
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral

/-!
# The Bessel-Laplace Mellin integral

The Mellin transform of the modified Bessel function of the second kind
multiplied by an exponential is a quotient of Gamma functions.
`Complex.hasMellin_besselK_mul_exp_neg_mul` gives the value at any nonnegative rate.
At every nonnegative rate `a`, the Mellin integral converges absolutely for
`-Re s - 1 < Re t < Re s`. The denominator of the Gamma quotient includes the
rate factor `(2 * a) ^ (s + 1 / 2)`. Analyticity of the quotient in the order
parameter `t` transfers to the integral on this strip, in particular at zero
when `Re s > 0`.

The proof uses `Complex.besselK_eq_kummerU` and `Complex.kummerU_eq_integral` for the
Laplace representation and the Gamma rate-family theorems for the Mellin integral.

See Gross and Zagier, *Heegner points and derivatives of L-series*, IV §6,
proof of Proposition (6.2), p. 299, and DLMF 10.39.6, 13.4.4 and 5.12.3.
-/

public section

open MeasureTheory Set Complex.HadamardThreeLines
open TauCeti.Complex.HadamardThreeLines

namespace Complex

/-- For `Re t > -1` and `x > 0`, Tricomi's integral gives the exponential-weighted
Bessel function of order `t + 1/2` as a Laplace integral on the positive half-line. -/
private theorem besselK_mul_exp_neg_eq_integral {t : ℂ} {x : ℝ} (ht : -1 < t.re) (hx : 0 < x) :
    besselK (t + 1 / 2) x * exp (-(x : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * (2 * (x : ℂ)) ^ (t + 1 / 2) / Gamma (t + 1) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t *
          exp (-(2 * (x : ℂ) * (1 + (u : ℂ)))) := by
  have ht1 : 0 < (t + 1).re := by simp; linarith
  have hx2 : 0 < (2 * (x : ℂ)).re := by
    simpa only [two_mul, add_re, ofReal_re] using add_pos hx hx
  have hshift :
      exp (-(x : ℂ)) * exp (-(x : ℂ)) *
        (∫ u in Ioi (0 : ℝ), exp (-(2 * (x : ℂ) * (u : ℂ))) *
          (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t) =
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t *
          exp (-(2 * (x : ℂ) * (1 + (u : ℂ)))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have he : exp (-(x : ℂ)) * exp (-(x : ℂ)) * exp (-(2 * (x : ℂ) * (u : ℂ))) =
        exp (-(2 * (x : ℂ) * (1 + (u : ℂ)))) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    rw [← he]
    ring
  have hparam : t + 1 / 2 + 1 / 2 = t + 1 := by ring
  have hparam' : 2 * (t + 1 / 2) + 1 = 2 * t + 2 := by ring
  have hleft : t + 1 - 1 = t := by ring
  have hright : 2 * t + 2 - (t + 1) - 1 = t := by ring
  rw [besselK_eq_kummerU (t + 1 / 2) (ofReal_ne_zero.mpr hx.ne'), hparam, hparam']
  rw [kummerU_eq_integral ht1 hx2, hleft, hright, ← hshift]
  simp only [div_eq_mul_inv]
  ring

/-- For `Re t > -1`, positive rate `a` and positive height `y`, the weighted Bessel
kernel is a mixture of Gamma kernels. -/
private theorem cpow_mul_besselK_mul_exp_neg_eq_integral {s t : ℂ} {a y : ℝ}
    (ht : -1 < t.re) (ha : 0 < a) (hy : 0 < y) :
    (y : ℂ) ^ (s - 1 / 2) *
        (besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))) =
      ((Real.sqrt Real.pi : ℂ) * ((2 * a : ℝ) : ℂ) ^ (t + 1 / 2) / Gamma (t + 1)) *
        ((y : ℂ) ^ (s + t) * ∫ u in Ioi (0 : ℝ),
          (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t *
            exp (-(((2 * a : ℝ) : ℂ) * (1 + (u : ℂ)) * (y : ℂ)))) := by
  rw [besselK_mul_exp_neg_eq_integral ht (mul_pos ha hy)]
  have hb : 0 ≤ 2 * a := by positivity
  have hc : 2 * ((a * y : ℝ) : ℂ) = ((2 * a : ℝ) : ℂ) * (y : ℂ) := by
    push_cast
    ring
  have hpow : (y : ℂ) ^ (s - 1 / 2) * (y : ℂ) ^ (t + 1 / 2) = (y : ℂ) ^ (s + t) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hy.ne')]
    congr 1
    ring
  rw [hc, ofReal_mul_cpow hb]
  have hi : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t *
      exp (-((((2 * a : ℝ) : ℂ) * (y : ℂ)) * (1 + (u : ℂ))))) =
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t *
        exp (-(((2 * a : ℝ) : ℂ) * (1 + (u : ℂ)) * (y : ℂ))) := by
    refine setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun u _ ↦ ?_
    rw [mul_right_comm _ (y : ℂ) (1 + (u : ℂ))]
  rw [hi]
  rw [← hpow]
  ring

-- The Laplace and beta prefactors share a Gamma factor and opposite powers of the rate.
private theorem sqrt_pi_mul_cpow_div_Gamma_mul_eq_div_Gamma_mul_cpow {b s t : ℂ}
    (hb : b ≠ 0) (hG : Gamma (t + 1) ≠ 0) :
    ((Real.sqrt Real.pi : ℂ) * b ^ (t + 1 / 2) / Gamma (t + 1)) *
        (Gamma (s + t + 1) * (b ^ (-(s + t + 1)) *
          (Gamma (t + 1) * Gamma (s - t) / Gamma (s + 1)))) =
      (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * b ^ (s + 1 / 2)) := by
  have hpow : b ^ (t + 1 / 2) * b ^ (-(s + t + 1)) =
      (b ^ (s + 1 / 2))⁻¹ := by
    rw [← cpow_add _ _ hb, ← cpow_neg]
    congr 1
    ring
  calc
    _ = (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) *
        (Gamma (s + 1))⁻¹ * ((b ^ (t + 1 / 2) * b ^ (-(s + t + 1))) *
          ((Gamma (t + 1))⁻¹ * Gamma (t + 1))) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hpow, inv_mul_cancel₀ hG, mul_one]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- At a positive rate, with `Re t > -1` and both numerator Gamma arguments in the
right half-plane, the Mellin integral converges and equals the Gamma quotient. -/
private theorem hasMellin_besselK_mul_exp_neg_mul_of_neg_one_lt {a : ℝ} (ha : 0 < a) {s t : ℂ}
    (hp : 0 < (s + t + 1).re) (ht : -1 < t.re) (hts : t.re < s.re) :
    HasMellin (fun y : ℝ ↦
      besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))) (s + 1 / 2)
      ((Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * ((2 * a : ℝ) : ℂ) ^ (s + 1 / 2))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let b : ℝ := 2 * a
  let A (u : ℝ) : ℂ := (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t
  let r (u : ℝ) : ℂ := (b : ℂ) * (1 + (u : ℂ))
  let C : ℂ := (Real.sqrt Real.pi : ℂ) * (b : ℂ) ^ (t + 1 / 2) / Gamma (t + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  have ht1 : 0 < (t + 1).re := by simp; linarith
  have hr : AEStronglyMeasurable r μ := (by fun_prop : Continuous r).aestronglyMeasurable
  have hpos : ∀ᵐ u ∂μ, 0 < (r u).re := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    simpa [r] using mul_pos hb (by linarith [mem_Ioi.mp hu] : 0 < 1 + u)
  have htsRate : t.re + t.re + 1 < (s + t + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hnorm : Integrable (fun u ↦ ‖A u‖ * (r u).re ^ (-(s + t + 1).re)) μ := by
    simpa only [A, r, μ, IntegrableOn, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_re, one_re] using integrableOn_norm_cpow_mul_one_add_cpow_mul_rpow (b := b) ht htsRate
  have hpShift : s + t + 1 - 1 = s + t := by ring
  have hsShift : s + 1 / 2 - 1 = s - 1 / 2 := by ring
  have hkernel (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (y : ℂ) ^ (s + 1 / 2 - 1) *
          (besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))) =
        C * ((y : ℂ) ^ (s + t + 1 - 1) * ∫ u, A u * exp (-(r u * y)) ∂μ) := by
    rw [hpShift, hsShift]
    simpa only [μ, A, r, C, b] using
      cpow_mul_besselK_mul_exp_neg_eq_integral ht ha (mem_Ioi.mp hy)
  -- The rate-family theorems use this same bound for convergence and evaluation.
  refine ⟨?_, ?_⟩
  · simp only [MellinConvergent, smul_eq_mul]
    exact IntegrableOn.congr_fun
      ((TauCeti.integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi hp hr hpos hnorm).const_mul C)
      (fun y hy ↦ (hkernel y hy).symm) measurableSet_Ioi
  · have hBetaIntegral :
        (∫ u, A u * r u ^ (-(s + t + 1)) ∂μ) =
          (b : ℂ) ^ (-(s + t + 1)) * (Gamma (t + 1) * Gamma (s - t) / Gamma (s + 1)) := by
      simpa only [show s + t + 1 - t = s + 1 by ring,
        show s + 1 - (t + 1) = s - t by ring] using
        integral_cpow_mul_one_add_cpow_mul_mul_one_add_cpow_neg (b : ℂ) ht htsRate
    calc
      _ = ∫ y in Ioi (0 : ℝ), C *
          ((y : ℂ) ^ (s + t + 1 - 1) * ∫ u, A u * exp (-(r u * y)) ∂μ) := by
        unfold mellin
        simp only [smul_eq_mul]
        exact setIntegral_congr_fun measurableSet_Ioi hkernel
      _ = C * (Gamma (s + t + 1) * ∫ u, A u * r u ^ (-(s + t + 1)) ∂μ) := by
        rw [integral_const_mul, TauCeti.integral_cpow_mul_integral_mul_exp_neg_mul_Ioi
          hp hr hpos hnorm]
      _ = _ := by
        rw [hBetaIntegral]
        exact sqrt_pi_mul_cpow_div_Gamma_mul_eq_div_Gamma_mul_cpow
          (ofReal_ne_zero.mpr hb.ne') (Gamma_ne_zero_of_re_pos ht1)

/-- At a nonnegative rate, the exponential times the modified Bessel function of order
`t + 1/2` has the stated Mellin value at `s + 1/2` on `-Re s - 1 < Re t < Re s`.
At zero rate, the Bessel kernel and the Gamma quotient both vanish under the library's
conventions for the Bessel function at zero and division by zero. -/
theorem hasMellin_besselK_mul_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) {s t : ℂ}
    (hp : 0 < (s + t + 1).re) (hts : t.re < s.re) :
    HasMellin (fun y : ℝ ↦
      besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))) (s + 1 / 2)
      ((Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * ((2 * a : ℝ) : ℂ) ^ (s + 1 / 2))) := by
  rcases ha.eq_or_lt with rfl | ha
  · have hs : s + 1 / 2 ≠ 0 := by
      intro h
      have hre := congrArg re h
      simp only [add_re, div_ofNat_re, one_re, zero_re] at hre hp
      linarith
    have hs' : s + (2 : ℂ)⁻¹ ≠ 0 := by simpa only [one_div] using hs
    simp [HasMellin, MellinConvergent, mellin, zero_cpow hs']
  by_cases ht : -1 < t.re
  · exact hasMellin_besselK_mul_exp_neg_mul_of_neg_one_lt ha hp ht hts
  · have h₁ : s + (-t - 1) + 1 = s - t := by ring
    have h₂ : s - (-t - 1) = s + t + 1 := by ring
    have h₃ : -t - 1 + 1 / 2 = -(t + 1 / 2) := by ring
    have hp' : 0 < (s + (-t - 1) + 1).re := by simpa [h₁] using hts
    have ht' : -1 < (-t - 1).re := by simp; linarith
    have hts' : (-t - 1).re < s.re := by simp at hp ⊢; linarith
    simpa only [h₁, h₂, h₃, besselK_neg, mul_right_comm (Real.sqrt Real.pi : ℂ)
      (Gamma (s - t)) (Gamma (s + t + 1))] using
      hasMellin_besselK_mul_exp_neg_mul_of_neg_one_lt ha hp' ht' hts'

/-- At a nonnegative rate `a`, the Bessel-Laplace Mellin integral converges
absolutely when `-Re s - 1 < Re t < Re s`. -/
theorem integrableOn_cpow_mul_besselK_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 ≤ a) {s t : ℂ}
    (hp : 0 < (s + t + 1).re) (hts : t.re < s.re) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1 / 2) *
      (besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ)))) (Ioi 0) := by
  have hshift : s + 1 / 2 - 1 = s - 1 / 2 := by ring
  simpa only [MellinConvergent, smul_eq_mul, hshift] using
    (hasMellin_besselK_mul_exp_neg_mul ha hp hts).1

/-- The Gross-Zagier Bessel-Laplace Mellin identity at rate `2πm` for `m ≥ 0`.
The order parameter `t` satisfies `-Re s - 1 < Re t < Re s`. -/
theorem integral_cpow_mul_besselK_mul_exp_neg_two_pi_mul_Ioi
    {m : ℝ} (hm : 0 ≤ m) {s t : ℂ}
    (hp : 0 < (s + t + 1).re) (hts : t.re < s.re) :
    (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1 / 2) *
      (besselK (t + 1 / 2) ((2 * Real.pi * m * y : ℝ) : ℂ) *
        exp (-((2 * Real.pi * m * y : ℝ) : ℂ)))) =
      (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * ((4 * Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2)) := by
  have hshift : s + 1 / 2 - 1 = s - 1 / 2 := by ring
  have hscale : 2 * (2 * Real.pi * m) = 4 * Real.pi * m := by ring
  simpa only [mellin, smul_eq_mul, hshift, hscale] using
    (hasMellin_besselK_mul_exp_neg_mul (a := 2 * Real.pi * m) (by positivity) hp hts).2

/-- The product of `√π`, `Γ(s + t + 1)` and `Γ(s - t)`, divided by a constant
`c`, is analytic in `t` on the strip `-Re s - 1 < Re t < Re s`. -/
theorem analyticOnNhd_mul_Gamma_add_mul_Gamma_sub_div (s c : ℂ) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦
      (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) / c)
      (verticalStrip (-s.re - 1) s.re) := by
  intro t ht
  have ⟨hl, hr⟩ := mem_verticalStrip_iff.mp ht
  have hst : 0 < (s + t + 1).re := by simp only [add_re, one_re]; linarith
  have h₁ : AnalyticAt ℂ Gamma (s + t + 1) :=
    analyticAt_Gamma (ne_neg_natCast_of_re_pos hst)
  have h₂ : AnalyticAt ℂ Gamma (s - t) :=
    analyticAt_Gamma (ne_neg_natCast_of_re_pos (by simpa only [sub_re, sub_pos] using hr))
  simp only [div_eq_mul_inv]
  fun_prop

/-- At a nonnegative rate `a`, the Bessel-Laplace Mellin integral is analytic in the
order parameter `t` on the strip `-Re s - 1 < Re t < Re s`. -/
theorem analyticOnNhd_integral_cpow_mul_besselK_mul_exp_neg_mul_Ioi
    {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦ ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1 / 2) *
      (besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))))
      (verticalStrip (-s.re - 1) s.re) := by
  refine AnalyticOnNhd.congr (isOpen_verticalStrip (-s.re - 1) s.re)
    (analyticOnNhd_mul_Gamma_add_mul_Gamma_sub_div s
      (Gamma (s + 1) * ((2 * a : ℝ) : ℂ) ^ (s + 1 / 2))) ?_
  intro t ht
  have ⟨hl, hr⟩ := mem_verticalStrip_iff.mp ht
  have hst : 0 < (s + t + 1).re := by simp only [add_re, one_re]; linarith
  have hshift : s + 1 / 2 - 1 = s - 1 / 2 := by ring
  simpa only [mellin, smul_eq_mul, hshift] using
    (hasMellin_besselK_mul_exp_neg_mul ha hst hr).2.symm

/-- For `Re s > 0`, the product of `√π`, `Γ(s + t + 1)` and `Γ(s - t)`,
divided by a constant `c`, is analytic in `t` at zero. -/
theorem analyticAt_mul_Gamma_add_mul_Gamma_sub_div (s c : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (fun t : ℂ ↦
      (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) / c) 0 :=
  analyticOnNhd_mul_Gamma_add_mul_Gamma_sub_div s c 0
    (mem_verticalStrip_iff.mpr ⟨by rw [zero_re]; linarith, by simpa only [zero_re] using hs⟩)

/-- At a nonnegative rate `a` and for `Re s > 0`, the Bessel-Laplace Mellin integral
is analytic in the order parameter `t` at zero. -/
theorem analyticAt_integral_cpow_mul_besselK_mul_exp_neg_mul_Ioi
    {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun t : ℂ ↦ ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1 / 2) *
      (besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ)))) 0 :=
  analyticOnNhd_integral_cpow_mul_besselK_mul_exp_neg_mul_Ioi ha s 0
    (mem_verticalStrip_iff.mpr ⟨by rw [zero_re]; linarith, by simpa only [zero_re] using hs⟩)

end Complex
