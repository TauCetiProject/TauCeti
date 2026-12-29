/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.KummerLaplace
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Exp.Substitution
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponential integrals for the incomplete Gamma functions

This file proves integrals of exponentials over a half-line for the incomplete Gamma functions
(DLMF §8.6(i)).

For the upper function and `Re z > 0`: `Γ(a, z) = z^a ∫₁^∞ e^{−zt} t^{a−1} dt`, and its form
`Γ(a, z) = z^a ∫₀^∞ e^{at − z e^t} dt` after an exponential substitution, both for every `a`.

For the lower function, `Re a > 0` and every complex `z`:
`γ(a, z) = z^a ∫₀^∞ e^{−at − z e^{−t}} dt`.

## Main results

* `Complex.upperIncompleteGamma_eq_cpow_mul_integral_Ioi_one`:
  `Γ(a, z) = z^a ∫₁^∞ e^{−zt} t^{a−1} dt` for `Re z > 0`.
* `Complex.upperIncompleteGamma_eq_cpow_mul_integral_exp`: DLMF 8.6.7 for `Re z > 0`.
* `Complex.lowerIncompleteGamma_eq_cpow_mul_integral_exp`: DLMF 8.6.3 for `Re a > 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §8.6(i), 8.6.3 and 8.6.7,
  <https://dlmf.nist.gov/8.6.i>.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

/-- For `Re z > 0`, `Γ(a, z) = z^a ∫₁^∞ e^{−zt} t^{a−1} dt`: the integral of DLMF 8.2.2 along the
ray from `z` in the direction of `z`. -/
theorem upperIncompleteGamma_eq_cpow_mul_integral_Ioi_one (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma a z =
      z ^ a * ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * (t : ℂ) ^ (a - 1) := by
  have h := kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma a (Or.inl hz)
  rw [kummerLaplace_eq_integral_of_re_pos 0 (a - 1) hz] at h
  -- substitute `t = s + 1`, which maps `(0, ∞)` onto `(1, ∞)`
  have hshift : ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * (t : ℂ) ^ (a - 1) =
      cexp (-z) * ∫ s in Ioi (0 : ℝ), cexp (-z * s) * (s : ℂ) ^ 0 * (1 + (s : ℂ)) ^ (a - 1) := by
    rw [← zero_add (1 : ℝ), ← TauCeti.integral_comp_add_right_Ioi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [pow_zero, mul_one, ofReal_add, ofReal_one, add_comm _ (1 : ℂ)]
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  have hz0 : z ^ a ≠ 0 := by simp [cpow_eq_zero_iff, slitPlane_ne_zero (Or.inl hz)]
  rw [hshift, h, cpow_neg, Complex.exp_neg]
  field_simp

/-- **DLMF 8.6.7**: for `Re z > 0`, `Γ(a, z) = z^a ∫₀^∞ e^{at − z e^t} dt`. -/
theorem upperIncompleteGamma_eq_cpow_mul_integral_exp (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma a z = z ^ a * ∫ t in Ioi (0 : ℝ), cexp (a * t - z * cexp t) := by
  -- substitute `u = e^t` in `Γ(a, z) = z^a ∫₁^∞ e^{−zu} u^{a−1} du`
  rw [upperIncompleteGamma_eq_cpow_mul_integral_Ioi_one a hz, ← Real.exp_zero,
    ← integral_comp_exp_Ioi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [real_smul, TauCeti.ofReal_exp_cpow]
  rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf

/-- **DLMF 8.6.3**: for `Re a > 0` and every `z`, `γ(a, z) = z^a ∫₀^∞ e^{−at − z e^{−t}} dt`. -/
theorem lowerIncompleteGamma_eq_cpow_mul_integral_exp {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    lowerIncompleteGamma a z =
      z ^ a * ∫ t in Ioi (0 : ℝ), cexp (-(a * t) - z * cexp (-t)) := by
  -- substitute `s = e^{−t}` in `γ(a, z) = z^a ∫₀¹ s^{a−1} e^{−zs} ds`
  have hsub := TauCeti.integral_comp_exp_neg_Ioi
    (fun s : ℝ => (s : ℂ) ^ (a - 1) * cexp (-(z * s))) 0
  rw [neg_zero, Real.exp_zero] at hsub
  rw [lowerIncompleteGamma_eq_integral ha, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← hsub]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [real_smul, TauCeti.ofReal_exp_cpow]
  rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  ring_nf

end Complex
