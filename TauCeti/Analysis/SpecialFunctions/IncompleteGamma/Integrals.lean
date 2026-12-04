/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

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

/-- For `Re p > 0` and `Re z > 0`, `(t, v) ↦ t^{p−1} e^{−zt} e^{−(1 + t)v}` is integrable on
`(0, ∞) × (0, ∞)`. -/
private theorem integrable_cpow_mul_exp_neg_mul_mul_exp_neg_one_add_mul {p z : ℂ} (hp : 0 < p.re)
    (hz : 0 < z.re) :
    Integrable (Function.uncurry fun t v : ℝ =>
        (t : ℂ) ^ (p - 1) * cexp (-(z * t)) * cexp (-((1 + t) * v)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  -- dominate by the product `‖t^{p−1} e^{−zt}‖ e^{−v}`
  have hg := ((integrableOn_cpow_mul_exp_neg_mul_Ioi hp hz).norm).mul_prod
    (integrableOn_exp_neg_Ioi 0)
  rw [Measure.prod_restrict] at hg ⊢
  refine hg.mono' ?_ (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    fun x hx => ?_)
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_)
      (measurableSet_Ioi.prod measurableSet_Ioi)
    have hx1 : ((x.1 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx.1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) (by fun_prop)
    exact (continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).cpow
      continuousAt_const hx1
  · obtain ⟨ht, hv⟩ := hx
    simp only [mem_Ioi] at ht hv
    simp only [Function.uncurry, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    simp only [neg_re, mul_re, add_re, one_re, ofReal_re, add_im, one_im, ofReal_im,
      add_zero, mul_zero, sub_zero]
    nlinarith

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
  set F : ℝ → ℝ → ℂ := fun t v => (t : ℂ) ^ (p - 1) * cexp (-(z * t)) * cexp (-((1 + t) * v))
    with hF
  have hinv (t : ℝ) (ht : 0 ≤ t) :
      ∫ v in Ioi (0 : ℝ), cexp (-((1 + t) * v)) = (1 + (t : ℂ))⁻¹ := by
    have h := integral_exp_mul_complex_Ioi (a := -(1 + (t : ℂ))) (by simp; linarith) 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
    rw [h, neg_div, div_neg, neg_neg, one_div]
  -- the inner integral in `t` is the Gamma integral with rate `z + v`
  have hinner (v : ℝ) (hv : 0 < v) :
      ∫ t in Ioi (0 : ℝ), F t v = cexp (-(v : ℂ)) * (Gamma p * (z + v) ^ (-p)) := by
    have hzv : 0 < (z + v).re := by simp only [add_re, ofReal_re]; linarith
    rw [← integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hp hzv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hF]
    rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  have key : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) =
      Gamma p * ∫ v in Ioi (0 : ℝ), (z + v) ^ (-p) * cexp (-(v : ℂ)) :=
    calc ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t)
        = ∫ t in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F t v := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          simp only [hF]
          rw [integral_const_mul, hinv t (le_of_lt ht), div_eq_mul_inv]
      _ = ∫ v in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F t v := integral_integral_swap
            (integrable_cpow_mul_exp_neg_mul_mul_exp_neg_one_add_mul hp hz)
      _ = ∫ v in Ioi (0 : ℝ), Gamma p * ((z + v) ^ (-p) * cexp (-(v : ℂ))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
          rw [hinner v hv]
          ring
      _ = Gamma p * ∫ v in Ioi (0 : ℝ), (z + v) ^ (-p) * cexp (-(v : ℂ)) :=
          integral_const_mul _ _
  rw [upperIncompleteGamma_def, sub_sub_cancel_left, key]
  field_simp [Gamma_ne_zero_of_re_pos hp]

end Complex
