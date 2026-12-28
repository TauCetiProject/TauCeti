/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gamma.RateFamily

/-!
# Real-line integrals for the upper incomplete Gamma function

This file proves the Laplace form DLMF 8.6.4 of the upper incomplete Gamma function,
`Γ(a, z) = e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−zt}/(1 + t) dt`, on the right half-plane.

## Main results

* `Complex.upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral`: DLMF 8.6.4 for `Re a < 1`
  and `Re z > 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §8.6(i), <https://dlmf.nist.gov/8.6.E4>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (11.10), p. 279.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

/-- **DLMF 8.6.4** on the right half-plane: for `Re a < 1` and `Re z > 0`,
`Γ(a, z) = e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−zt}/(1 + t) dt`. -/
theorem upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral {a z : ℂ} (ha : a.re < 1)
    (hz : 0 < z.re) :
    upperIncompleteGamma a z =
      cexp (-z) / Gamma (1 - a) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(z * t)) / (1 + t) := by
  -- Write `1/(1 + t) = ∫₀^∞ e^{−(1 + t)v} dv`, exchange the order of integration, and recognize
  -- `Γ(1 − a) ∫₀^∞ (z + v)^{a−1} e^{−v} dv` as the ray integral of `Γ(a, z)`.
  obtain ⟨p, rfl⟩ : ∃ p, a = 1 - p := ⟨1 - a, (sub_sub_cancel 1 a).symm⟩
  have hp : 0 < p.re := by
    rw [sub_re, one_re] at ha
    linarith
  rw [sub_sub_cancel, neg_sub]
  have hinv (t : ℝ) (ht : 0 ≤ t) :
      ∫ v in Ioi (0 : ℝ), cexp (-((1 + t) * v)) = (1 + (t : ℂ))⁻¹ := by
    have h := integral_exp_mul_complex_Ioi (a := -(1 + (t : ℂ))) (by simp; linarith) 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
    rw [h, neg_div, div_neg, neg_neg, one_div]
  have hint : IntegrableOn (fun v : ℝ => ‖cexp (-(v : ℂ))‖ * (z + v).re ^ (-p.re))
      (Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).mul_const (z.re ^ (-p.re))).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
    have hv' : 0 < v := hv
    simp only [norm_exp, neg_re, ofReal_re, add_re, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hz (le_add_of_nonneg_right hv'.le) (neg_nonpos.mpr hp.le))
      (Real.exp_pos _).le
  have key : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) =
      Gamma p * ∫ v in Ioi (0 : ℝ), (z + v) ^ (-p) * cexp (-(v : ℂ)) := by
    have h := TauCeti.integral_cpow_mul_integral_mul_exp_neg_mul_Ioi
      (g := fun v : ℝ => cexp (-(v : ℂ))) (r := fun v : ℝ => z + v) hp (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
        simpa using add_pos hz (show 0 < v from hv)) hint
    simp only [mul_comm (cexp _) (_ ^ (-p))] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [div_eq_mul_inv, mul_assoc, ← hinv t (le_of_lt ht), ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [upperIncompleteGamma_def, sub_sub_cancel_left, key]
  field_simp [Gamma_ne_zero_of_re_pos hp]

end Complex
