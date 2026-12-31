/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.FractionalIntegral
public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries

/-!
# Fractional integrals of Mittag-Leffler functions

For `α, μ > 0` and `Re β > 0`, Riemann–Liouville integration of order `μ` shifts the second
parameter of `t^(β-1) E_{α,β}(c t^α)` from `β` to `β + μ`. Together with the first recurrence in
`β`, this gives the Volterra equation `u = 1 + c I^α u` for `u(t) = E_{α,1}(c t^α)` on the
closed half-line. This is the integral equation for homogeneous fractional relaxation.

We use `IntervalIntegrable.hasSum_integral_pow_mul` with the continuous function `t ↦ t^α`.
Both endpoint singularities belong to the weight `t^(β-1) (x-t)^(μ-1)`, whose moments are
given by the complex power rule `TauCeti.fractionalIntegral_cpow`.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer, 2014, Lemma 3.24 and (3.7.44), pp. 49–50, (4.4.5),
  p. 61, and (4.10.8), p. 86.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- The normalized beta moment of the `k`-th term. The factor `Γ(αk + β)` from the moment
cancels the denominator of the coefficient. -/
private theorem integral_mittagLefflerTerm {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) {β : ℂ}
    (hβ : 0 < β.re) (c : ℂ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (Real.Gamma μ)⁻¹ • (c ^ k / Gamma (α * k + β) *
      ∫ t in (0 : ℝ)..x, ((t ^ α : ℝ) : ℂ) ^ k *
        ((t : ℂ) ^ (β - 1) * ((x : ℂ) - t) ^ ((μ : ℂ) - 1))) =
    (x : ℂ) ^ (β + μ - 1) * ((c * ((x ^ α : ℝ) : ℂ)) ^ k / Gamma (α * k + (β + μ))) := by
  have hw : 0 < (α * k + β : ℂ).re := by
    simp only [add_re, mul_re, ofReal_re, natCast_re, ofReal_im, natCast_im, mul_zero, sub_zero]
    positivity
  have hmoment :
      (Real.Gamma μ)⁻¹ • (∫ t in (0 : ℝ)..x, ((t ^ α : ℝ) : ℂ) ^ k *
          ((t : ℂ) ^ (β - 1) * ((x : ℂ) - t) ^ ((μ : ℂ) - 1))) =
        fractionalIntegral μ (fun t : ℝ ↦ (t : ℂ) ^ (α * k + β - 1)) x := by
    rw [fractionalIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun t ht ↦ ?_
    rw [ofReal_cpow ht.1.le, ← cpow_mul_nat, ← mul_assoc,
      ← cpow_add _ _ (ofReal_ne_zero.2 ht.1.ne'), ← add_sub_assoc]
    rw [real_smul, ofReal_cpow (sub_nonneg.2 ht.2.le), ofReal_sub, ofReal_sub, ofReal_one,
      mul_comm]
  have hpow : (x : ℂ) ^ (α * k + β + μ - 1) =
      ((x ^ α : ℝ) : ℂ) ^ k * (x : ℂ) ^ (β + μ - 1) := by
    rw [add_assoc, add_sub_assoc, cpow_add _ _ (ofReal_ne_zero.2 hx.ne'), cpow_mul_nat,
      ofReal_cpow hx.le]
  have hΓ := Gamma_ne_zero_of_re_pos hw
  rw [← mul_smul_comm, hmoment, fractionalIntegral_cpow hμ hw hx, hpow,
    add_assoc (α * k : ℂ) β, mul_pow]
  field_simp

/-- Riemann–Liouville integration of order `μ` shifts the second parameter of the weighted
Mittag-Leffler function by `μ` at every positive argument. -/
theorem fractionalIntegral_rpow_mul_mittagLeffler {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {β : ℂ}
    (hβ : 0 < β.re) (c : ℂ) {x : ℝ} (hx : 0 < x) :
    fractionalIntegral μ
        (fun t : ℝ ↦ (t : ℂ) ^ (β - 1) * mittagLeffler α β (c * ((t ^ α : ℝ) : ℂ))) x =
      (x : ℂ) ^ (β + μ - 1) * mittagLeffler α (β + μ) (c * ((x ^ α : ℝ) : ℂ)) := by
  have hg : IntervalIntegrable (fun t : ℝ ↦
      (t : ℂ) ^ (β - 1) * ((x : ℂ) - t) ^ ((μ : ℂ) - 1)) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
    simpa only [sub_zero, ofReal_sub] using
      integrableOn_Ioo_sub_cpow_mul_sub_cpow hβ (b := μ) hμ 0 x
  have hs := hg.hasSum_integral_pow_mul (Real.continuous_rpow_const hα.le).continuousOn
    (c := fun k ↦ c ^ k / Gamma (α * k + β)) (fun k ↦ k)
    (f := fun t ↦ mittagLeffler α β (c * ((t ^ α : ℝ) : ℂ))) (fun t _ ↦ by
      refine (hasSum_mittagLeffler hα β _).congr_fun fun k ↦ ?_
      rw [mul_pow, div_mul_eq_mul_div])
  have hsum := (hasSum_mittagLeffler hα (β + μ) (c * ((x ^ α : ℝ) : ℂ))).mul_left
    ((x : ℂ) ^ (β + μ - 1))
  rw [← (hs.const_smul (Real.Gamma μ)⁻¹).unique
    (hsum.congr_fun (integral_mittagLefflerTerm hα.le hμ hβ c hx)), fractionalIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun t ht ↦ ?_
  rw [real_smul, ofReal_cpow (sub_nonneg.2 ht.2.le), ofReal_sub, ofReal_sub, ofReal_one]
  ring

/-- The Mittag-Leffler function solves the Abel–Volterra equation with constant datum `1`
on the closed half-line. -/
theorem mittagLeffler_eq_one_add_mul_fractionalIntegral {α : ℝ} (hα : 0 < α) (c : ℂ)
    {x : ℝ} (hx : 0 ≤ x) :
    mittagLeffler α 1 (c * ((x ^ α : ℝ) : ℂ)) =
      1 + c * fractionalIntegral α (fun t : ℝ ↦ mittagLeffler α 1 (c * ((t ^ α : ℝ) : ℂ))) x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [fractionalIntegral_def, Real.zero_rpow hα.ne']
  have h := fractionalIntegral_rpow_mul_mittagLeffler hα hα (β := 1) (by simp) c hx
  simp only [sub_self, cpow_zero, one_mul, add_comm (1 : ℂ), add_sub_cancel_right,
    ← ofReal_cpow hx.le] at h
  rw [mittagLeffler_eq_inv_Gamma_add_mul hα 1, Gamma_one, inv_one, h, mul_assoc]

/-- For `α ≥ 0` and `Re γ > -1`, the weighted Mittag–Leffler kernel is integrable on `(0, T]`. -/
theorem integrableOn_cpow_mul_mittagLeffler {α : ℝ} (hα : 0 ≤ α) {γ : ℂ} (hγ : -1 < γ.re)
    (β c : ℂ) (T : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ γ * mittagLeffler α β (c * ((s ^ α : ℝ) : ℂ)))
      (Ioc 0 T) := by
  have hE : Continuous fun s : ℝ ↦ mittagLeffler α β (c * ((s ^ α : ℝ) : ℂ)) := by
    rcases hα.eq_or_lt with rfl | hα
    · simp only [Real.rpow_zero]
      exact continuous_const
    exact (differentiable_mittagLeffler hα β).continuous.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα.le)))
  have hpow := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := T) hγ).1
  exact hpow.mul_continuousOn_of_subset hE.continuousOn measurableSet_Ioc isCompact_Icc
    Ioc_subset_Icc_self

end TauCeti
