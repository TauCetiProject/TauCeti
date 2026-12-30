/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.IntegralRepresentation
import TauCeti.Analysis.SpecialFunctions.Gaussian.RepeatedIntegral

/-!
# Bounds for the complex complementary error function

In the closed right half-plane the complex complementary error function is dominated by the
Gaussian `e^{−z²}`, whose modulus is `e^{−Re z²}`. This file proves

* `|erfc z| ≤ e^{−Re z²}` for `Re z ≥ 0`;
* `|erfc z| ≤ e^{−Re z²} / (√π Re z)` for `Re z > 0`;
* `|erfc z| ≤ 2 + e^{−Re z²}` for every `z`, by the reflection `erfc(−z) = 2 − erfc z`.

The second bound gives `erfc z → 0` whenever `Re z → ∞` and `Re z²` stays bounded below. This
includes the boundary rays `ph z = ±π/4`, on which `e^{−z²}` has modulus one. These are the
estimates needed to integrate `erfc` over a half-line.

The first is the Gaussian decay of the repeated Gaussian integral `Hh₀(√2 z) = √(π/2) erfc z`. The
second comes from the half-line integral `√π e^{z²} erfc z = ∫₀^∞ e^{−s²/4 − zs} ds`.

## Main results

* `TauCeti.Complex.norm_erfc_le_exp_neg_sq_re`,
  `TauCeti.Complex.norm_erfc_le_exp_neg_sq_re_div`,
  `TauCeti.Complex.norm_erfc_le_two_add_exp_neg_sq_re`: the three bounds.
* `TauCeti.Complex.tendsto_erfc_nhds_zero_of_tendsto_re_atTop`: the limit.
* `TauCeti.Complex.tendsto_erfc_mul_add_div_atTop`: `erfc (at + b/t) → 0` as `t → ∞`, for
  `a ≠ 0` with `|ph a| ≤ π/4`.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.2(i)](https://dlmf.nist.gov/7.2.i) and
  [§7.7(i)](https://dlmf.nist.gov/7.7.i).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti.Complex

/-- `erfc z = e^{−z²}/√π ∫₀^∞ e^{−s²/4 − zs} ds`, in norm. -/
private theorem norm_erfc_eq (z : ℂ) :
    ‖erfc z‖ = Real.exp (-(z ^ 2).re) / √π *
      ‖∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) ^ 2 / 4 - z * s)‖ := by
  have h := integral_Ioi_cexp_neg_sq_div_four_add_mul_eq_faddeeva (I * z)
  have hI (s : ℝ) : -(s : ℂ) ^ 2 / 4 + I * (I * z) * s = -(s : ℂ) ^ 2 / 4 - z * s := by
    linear_combination z * s * I_sq
  simp only [hI, faddeeva_I_mul] at h
  have hexp : Real.exp (-(z ^ 2).re) * Real.exp (z ^ 2).re = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [h, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_exp]
  field_simp
  linear_combination -‖erfc z‖ * hexp

/-- The norm of the integrand `e^{−s²/4 − zs}`. -/
private theorem norm_cexp_neg_sq_div_four_sub_mul (z : ℂ) (s : ℝ) :
    ‖cexp (-(s : ℂ) ^ 2 / 4 - z * s)‖ = Real.exp (-s ^ 2 / 4 - z.re * s) := by
  rw [Complex.norm_exp, sub_re, re_mul_ofReal]
  norm_cast

/-- In the closed right half-plane, `|erfc z| ≤ e^{−Re z²}`. This is the case `n = 0` of
`TauCeti.norm_repeatedGaussianIntegral_le`, at `√2 z`. -/
theorem norm_erfc_le_exp_neg_sq_re {z : ℂ} (hz : 0 ≤ z.re) : ‖erfc z‖ ≤ Real.exp (-(z ^ 2).re) := by
  have h := norm_repeatedGaussianIntegral_le 0 (z := √2 * z) (by rw [re_ofReal_mul]; positivity)
  have hexp : ((√2 * z.im) ^ 2 - (√2 * z.re) ^ 2) / 2 = -(z ^ 2).re := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, sq z, mul_re]
    ring
  rw [repeatedGaussianIntegral_zero_eq_erfc, mul_div_cancel_left₀ _ (ofReal_sqrt_ne_zero two_pos),
    repeatedGaussianIntegral_zero_zero, ofReal_re, re_ofReal_mul, im_ofReal_mul, hexp, norm_mul,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

/-- In the open right half-plane, `|erfc z| ≤ e^{−Re z²} / (√π Re z)`. -/
theorem norm_erfc_le_exp_neg_sq_re_div {z : ℂ} (hz : 0 < z.re) :
    ‖erfc z‖ ≤ Real.exp (-(z ^ 2).re) / (√π * z.re) := by
  have hint : ‖∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) ^ 2 / 4 - z * s)‖ ≤ z.re⁻¹ := by
    have hneg : -z.re < 0 := neg_lt_zero.2 hz
    have hv : ∫ s in Ioi (0 : ℝ), Real.exp (-z.re * s) = z.re⁻¹ := by
      rw [integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
    rw [← hv]
    refine norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi hneg 0) ?_
    filter_upwards with s
    rw [norm_cexp_neg_sq_div_four_sub_mul, Real.exp_le_exp]
    nlinarith [sq_nonneg s]
  rw [norm_erfc_eq, ← div_div, div_eq_mul_inv _ z.re]
  gcongr

/-- On the whole plane, `|erfc z| ≤ 2 + e^{−Re z²}`. The constant comes from the reflection
`erfc (−z) = 2 − erfc z`, which reduces the left half-plane to the right one. -/
theorem norm_erfc_le_two_add_exp_neg_sq_re (z : ℂ) : ‖erfc z‖ ≤ 2 + Real.exp (-(z ^ 2).re) := by
  rcases le_total 0 z.re with hz | hz
  · linarith [norm_erfc_le_exp_neg_sq_re hz]
  · have h := norm_erfc_le_exp_neg_sq_re (z := -z) (by simpa using hz)
    rw [neg_sq] at h
    rw [← neg_neg z, erfc_neg, neg_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_ofNat]
    gcongr

/-- `erfc` tends to `0` along every filter on which `Re z → ∞` while `Re z²` stays bounded
below, for example as `z → ∞` in the closed sector `|ph z| ≤ π/4`. -/
theorem tendsto_erfc_nhds_zero_of_tendsto_re_atTop {ι : Type*} {l : Filter ι} {u : ι → ℂ} {C : ℝ}
    (hu : Tendsto (fun x ↦ (u x).re) l atTop) (hu2 : ∀ᶠ x in l, C ≤ (u x ^ 2).re) :
    Tendsto (fun x ↦ erfc (u x)) l (𝓝 0) := by
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop (hu.const_mul_atTop hπ) : Tendsto (fun x ↦
      Real.exp (-C) / (√π * (u x).re)) l (𝓝 0))
  filter_upwards [hu.eventually_gt_atTop 0, hu2] with x hx hx2
  refine (norm_erfc_le_exp_neg_sq_re_div hx).trans ?_
  gcongr

/-- For `a ≠ 0` with `|ph a| ≤ π/4`, written as `|Im a| ≤ Re a`, and every complex `b`,
`erfc (at + b/t) → 0` as `t → ∞`. -/
theorem tendsto_erfc_mul_add_div_atTop {a : ℂ} (ha : |a.im| ≤ a.re) (ha0 : a ≠ 0) (b : ℂ) :
    Tendsto (fun t : ℝ ↦ erfc (a * t + b / t)) atTop (𝓝 0) := by
  have hre : 0 < a.re := re_pos_of_abs_im_le_re ha ha0
  refine tendsto_erfc_nhds_zero_of_tendsto_re_atTop (C := 2 * (a * b).re - |(b ^ 2).re|) ?_ ?_
  · simp only [add_re, re_mul_ofReal, div_ofReal_re]
    exact (tendsto_id.const_mul_atTop hre).atTop_add (tendsto_id.const_div_atTop b.re)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have hsq : (a * t + b / t) ^ 2 =
        a ^ 2 * ((t ^ 2 : ℝ) : ℂ) + (2 : ℝ) * (a * b) + b ^ 2 / ((t ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [hsq, add_re, add_re, re_mul_ofReal, re_ofReal_mul, div_ofReal_re]
    have h1 : |(b ^ 2).re / t ^ 2| ≤ |(b ^ 2).re| := by
      rw [abs_div, abs_of_nonneg (sq_nonneg t)]
      exact div_le_self (abs_nonneg _) (one_le_pow₀ ht)
    linarith [neg_abs_le ((b ^ 2).re / t ^ 2),
      mul_nonneg ((sq_re_nonneg_iff hre.le).2 ha) (sq_nonneg t)]

end TauCeti.Complex
