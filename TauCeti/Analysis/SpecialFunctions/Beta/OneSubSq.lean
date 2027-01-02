/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries

/-!
# Integrals against the weight `(1 − t²)^s` on `[0, 1]`

For a complex exponent `s` with `Re s > −1` the weight `(1 − t²)^s` is integrable on `[0, 1]`,
and its moments are Beta integrals:

`∫₀¹ (1 − t²)^s t^w dt = Γ((w + 1)/2) Γ(s + 1) / (2 Γ((w + 1)/2 + s + 1))` for `Re w > −1`.

These are the integrals behind Poisson's integrals for Bessel-type functions (with
`s = ν − 1/2`) and Sonine's finite integral, which are computed by integrating a power series
term by term.

This file uses the substitution `x = t²` from
`TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts` and `t = cos θ` from
`TauCeti.MeasureTheory.Function.Jacobian.OneDim`.

## Main results

* `Complex.intervalIntegrable_one_sub_sq_cpow`: integrability of `(1 − t²)^s` on `[0, 1]`.
* `Complex.intervalIntegrable_one_sub_sq_cpow_mul_cpow`: integrability of `(1 − t²)^s t^w` on
  `[0, 1]` for `Re w > −1`.
* `Complex.integral_one_sub_sq_cpow_mul_cpow`, `Complex.integral_one_sub_sq_cpow_mul_pow`,
  `Complex.integral_one_sub_sq_cpow_mul_pow_odd`: the moments against principal and natural
  powers, through `Complex.betaIntegral`.
* `Complex.hasSum_integral_one_sub_sq_cpow_mul`: term-by-term integration against the weight of
  an absolutely convergent power series on `[0, 1]`.
* `Complex.integral_one_sub_sq_cpow_mul_eq_integral_sin`: the trigonometric form
  `∫₀¹ (1 − t²)^s f(t) dt = ∫₀^{π/2} f(cos θ) (sin θ)^{2s+1} dθ`.

Adapted from `DLMF/Struve/Poisson.lean` in lean-DLMF (<https://github.com/bjbraams/lean-DLMF>),
where the weight is `(1 − t²)^{ν−1/2}`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Nat Real Interval

namespace Complex

/-- The kernel `(t² - ρ²)^(c - 1)` is integrable on `(0, t)` for `Re c > 0`. -/
theorem integrableOn_sq_sub_sq_cpow {c : ℂ} (hc : 0 < c.re) (t : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦ ((t ^ 2 - ρ ^ 2 : ℝ) : ℂ) ^ (c - 1)) (Ioo 0 t) := by
  -- its norm `(ρ + t)^(Re c - 1) (t - ρ)^(Re c - 1)` is a beta kernel on `(-t, t)`
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (not_lt.2 ht)]
    exact integrableOn_empty
  refine ((TauCeti.integrableOn_Ioo_sub_rpow_mul_sub_rpow hc hc (-t) t).mono_set
    (Ioo_subset_Ioo_left (by linarith))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
  have h1 : 0 < ρ - -t := by linarith [hρ.1]
  have h2 : 0 < t - ρ := sub_pos.2 hρ.2
  rw [show t ^ 2 - ρ ^ 2 = (ρ - -t) * (t - ρ) by ring, norm_cpow_eq_rpow_re_of_pos (mul_pos h1 h2),
    sub_re, one_re, Real.mul_rpow h1.le h2.le]

/-- For `Re s > −1` the weight `(1 − t²)^s` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_one_sub_sq_cpow {s : ℂ} (hs : -1 < s.re) :
    IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ s) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ s) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_cpow' (a := 1) (b := 0) hs).comp_sub_left 1
  have h2 : ContinuousOn (fun t : ℝ => ((1 + t : ℝ) : ℂ) ^ s) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    refine ContinuousAt.continuousWithinAt ?_
    have hmem : ((1 + t : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by linarith [ht.1])
    exact (continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt.cpow
      continuousAt_const hmem
  refine (h1.mul_continuousOn h2).congr_uIoo fun t ht => ?_
  rw [uIoo_of_le zero_le_one] at ht
  simp only
  rw [← ofReal_mul_cpow (by linarith [ht.2])]
  push_cast
  ring_nf

/-- For `Re s > −1` and `Re w > −1` the weighted power `(1 − t²)^s t^w` is integrable on
`[0, 1]`: near `0` the weight is continuous and near `1` the power is. -/
theorem intervalIntegrable_one_sub_sq_cpow_mul_cpow {s w : ℂ} (hs : -1 < s.re) (hw : -1 < w.re) :
    IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ w) volume 0 1 := by
  refine IntervalIntegrable.trans (b := 1 / 2) ?_ ?_
  · refine (intervalIntegral.intervalIntegrable_cpow' hw).continuousOn_mul fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    have hmem : 1 - (t : ℂ) ^ 2 ∈ slitPlane := by
      rw [← ofReal_one, ← ofReal_pow, ← ofReal_sub]
      exact ofReal_mem_slitPlane.2 (by nlinarith [ht.1, ht.2])
    exact ((continuous_const.sub
      ((continuous_ofReal.pow 2))).continuousAt.cpow continuousAt_const hmem).continuousWithinAt
  · refine ((intervalIntegrable_one_sub_sq_cpow hs).mono_set ?_).mul_continuousOn fun t ht => ?_
    · rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl
    rw [uIcc_of_le (by norm_num)] at ht
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.2 (by linarith [ht.1]))).continuousWithinAt

/-- The moments of the weight `(1 − t²)^s` on `[0, 1]` against a principal power, for
`Re s > −1` and `Re w > −1`:
`∫₀¹ (1 − t²)^s t^w dt = Γ((w + 1)/2) Γ(s + 1) / (2 Γ((w + 1)/2 + s + 1))`. -/
theorem integral_one_sub_sq_cpow_mul_cpow {s w : ℂ} (hs : -1 < s.re) (hw : -1 < w.re) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ w =
      Gamma ((w + 1) / 2) * Gamma (s + 1) / (2 * Gamma ((w + 1) / 2 + (s + 1))) := by
  have hu : 0 < ((w + 1) / 2 : ℂ).re := by
    simp only [div_ofNat_re, add_re, one_re]
    linarith
  have hv : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hsq := TauCeti.intervalIntegral.integral_two_mul_smul_comp_sq le_rfl zero_le_one
    (fun x : ℝ => (x : ℂ) ^ ((w + 1) / 2 - 1 : ℂ) * (1 - (x : ℂ)) ^ (s + 1 - 1))
  rw [zero_pow two_ne_zero, one_pow] at hsq
  rw [mul_comm (2 : ℂ), ← div_div, ← betaIntegral_eq_Gamma_mul_div _ _ hu hv,
    betaIntegral, ← hsq, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_
  have hw : (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ ((w + 1) / 2 - 1 : ℂ) = (t : ℂ) ^ w := by
    rw [ofReal_mul_ofReal_sq_cpow ht.1, show 2 * ((w + 1) / 2 - 1) + 1 = w by ring]
  rw [← hw, add_sub_cancel_right, real_smul]
  push_cast
  ring

/-- The moments of the weight `(1 − t²)^s` on `[0, 1]`, for `Re s > −1`:
`∫₀¹ (1 − t²)^s t^m dt = Γ((m + 1)/2) Γ(s + 1) / (2 Γ((m + 1)/2 + s + 1))`. -/
theorem integral_one_sub_sq_cpow_mul_pow {s : ℂ} (hs : -1 < s.re) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ m =
      Gamma ((m + 1) / 2) * Gamma (s + 1) / (2 * Gamma ((m + 1) / 2 + (s + 1))) := by
  have hm : -1 < (m : ℂ).re := by
    rw [natCast_re]
    linarith [m.cast_nonneg (α := ℝ)]
  simpa only [cpow_natCast] using integral_one_sub_sq_cpow_mul_cpow hs hm

/-- The odd moments of the weight `(1 − t²)^s` on `[0, 1]`, for `Re s > −1`:
`∫₀¹ (1 − t²)^s t^{2k+1} dt = k! Γ(s + 1) / (2 Γ(k + s + 2))`. -/
theorem integral_one_sub_sq_cpow_mul_pow_odd {s : ℂ} (hs : -1 < s.re) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ (2 * k + 1) =
      k ! * Gamma (s + 1) / (2 * Gamma (k + s + 2)) := by
  rw [integral_one_sub_sq_cpow_mul_pow hs, show (((2 * k + 1 : ℕ) : ℂ) + 1) / 2 = k + 1 by
    push_cast; ring, Gamma_nat_eq_factorial, show (k : ℂ) + 1 + (s + 1) = k + s + 2 by ring]

/-- Term-by-term integration against the weight `(1 − t²)^s`, `Re s > −1`: if
`f(t) = ∑ₖ cₖ t^{pₖ}` on `[0, 1]` (an unconditional sum, so that `∑ₖ ‖cₖ‖ < ∞`), then
`∫₀¹ (1 − t²)^s f(t) dt = ∑ₖ cₖ ∫₀¹ (1 − t²)^s t^{pₖ} dt`. -/
theorem hasSum_integral_one_sub_sq_cpow_mul {s : ℂ} (hs : -1 < s.re) {c : ℕ → ℂ}
    (p : ℕ → ℕ) {f : ℝ → ℂ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun k => c k * (t : ℂ) ^ p k) (f t)) :
    HasSum (fun k => c k * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ p k)
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * f t) := by
  simpa only [mul_comm, id_eq] using
    (intervalIntegrable_one_sub_sq_cpow hs).hasSum_integral_pow_mul
      continuousOn_id p (by simpa only [uIcc_of_le zero_le_one, id_eq] using hf)

/-- The trigonometric form of an integral against the weight `(1 − t²)^s` (the substitution
`t = cos θ`): `∫₀¹ (1 − t²)^s f(t) dt = ∫₀^{π/2} f(cos θ) (sin θ)^{2s+1} dθ`. -/
theorem integral_one_sub_sq_cpow_mul_eq_integral_sin (s : ℂ) (f : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * f t =
      ∫ θ in (0 : ℝ)..π / 2, f (Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * s + 1) := by
  rw [intervalIntegral.integral_zero_one_eq_integral_sin_smul_comp_cos]
  refine intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun θ hθ => ?_
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have h1 : 1 - ((Real.cos θ : ℝ) : ℂ) ^ 2 = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ] ]
    push_cast
    ring
  rw [h1, real_smul, ← ofReal_mul_ofReal_sq_cpow hsin]
  ring

end Complex
