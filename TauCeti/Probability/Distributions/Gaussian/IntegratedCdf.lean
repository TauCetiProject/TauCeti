/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of the Gaussian distribution function

Let `F` and `f` be the distribution function and the density of the Gaussian law `N(m, v)`. The
function `Ψ(x) = (x - m) F(x) + v f(x)` is the primitive of `F` that vanishes at `-∞`. This gives
the integral of `F` over a half-line `(-∞, a]`, and the area between `F` and a constant level `F(q)`
over an interval that contains `q`. For the standard law `Ψ(x) = x Φ(x) + φ(x)`.

The integral formulas include the variance `v = 0`. Then `F` is the indicator of `[m, ∞)`, the
density is `0` by convention, and `Ψ(x) = max (x - m) 0`, which is a primitive of `F` away from `m`.

These areas enter the `1`-Wasserstein distance from a Gaussian law to a law with finite support,
which is the area between the two distribution functions
(`TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub`). The distribution function of the
finitely supported law is constant between consecutive atoms. On an interval where `F` crosses that
constant level, the area is that of the second kind, with `q` the crossing point. On an interval
without a crossing, the difference has a fixed sign, and the area comes from the integral of `F`.

## Main results

* `TauCeti.Probability.hasDerivAt_sub_mul_cdf_add_mul_gaussianPDFReal`: `Ψ′ = F` for `v ≠ 0`.
* `TauCeti.Probability.integral_Iic_cdf_gaussianReal`: the integral of `F` over `(-∞, a]` is `Ψ(a)`.
* `TauCeti.Probability.intervalIntegral_cdf_gaussianReal`: the integral of `F` over `a..b`.
* `TauCeti.Probability.intervalIntegral_abs_cdf_gaussianReal_sub_cdf`: the integral of
  `|F - F(q)|` over `a..b` for `a ≤ q ≤ b`.
* `TauCeti.Probability.setIntegral_Ico_abs_sub_cdf_gaussianReal`: the integral of `|G - F|` over an
  interval `[a, b)` where `G` is almost everywhere constant, with a value `F(q)` for some `q` in
  `[a, b]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

/-- For `v ≠ 0`, the function `(x - m) F(x) + v f(x)` is a primitive of the distribution function
`F` of the Gaussian law `N(m, v)` with density `f`. -/
theorem hasDerivAt_sub_mul_cdf_add_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun x ↦ (x - m) * cdf (gaussianReal m v) x + v * gaussianPDFReal m v x)
      (cdf (gaussianReal m v) x) x := by
  refine ((((hasDerivAt_id' x).sub_const m).fun_mul (hasDerivAt_cdf_gaussianReal m hv x)).fun_add
    ((hasDerivAt_gaussianPDFReal m v x).const_mul (v : ℝ))).congr_deriv ?_
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  field_simp
  ring

/-- At variance `0`, the primitive `(x - m) F(x) + v f(x)` is the positive part of `x - m`. -/
private theorem sub_mul_cdf_add_mul_gaussianPDFReal_zero (m x : ℝ) :
    (x - m) * cdf (gaussianReal m 0) x + (0 : ℝ≥0) * gaussianPDFReal m 0 x = max (x - m) 0 := by
  rw [cdf_gaussianReal_zero, NNReal.coe_zero, zero_mul, add_zero]
  split_ifs with h
  · rw [mul_one, max_eq_left (sub_nonneg.2 h)]
  · rw [mul_zero, max_eq_right (sub_nonpos.2 (not_le.1 h).le)]

/-- The integral of the distribution function `F` of `N(m, v)` over `a..b` is the increment of
`(x - m) F(x) + v f(x)`, where `f` is the density. -/
theorem intervalIntegral_cdf_gaussianReal (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    ∫ x in a..b, cdf (gaussianReal m v) x =
      ((b - m) * cdf (gaussianReal m v) b + v * gaussianPDFReal m v b) -
        ((a - m) * cdf (gaussianReal m v) a + v * gaussianPDFReal m v a) := by
  have hi : IntervalIntegrable (cdf (gaussianReal m v)) volume a b :=
    (monotone_cdf _).intervalIntegrable
  rcases eq_or_ne v 0 with rfl | hv
  · rw [sub_mul_cdf_add_mul_gaussianPDFReal_zero, sub_mul_cdf_add_mul_gaussianPDFReal_zero]
    refine integral_eq_of_hasDerivAt_off_countable (fun x ↦ max (x - m) 0) _
      (countable_singleton m) (by fun_prop) (fun x hx ↦ ?_) hi
    rw [cdf_gaussianReal_zero]
    rcases lt_or_gt_of_ne (show x ≠ m from hx.2) with h | h
    · rw [ite_eq_right h.not_ge]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      exact max_eq_right (sub_nonpos.2 (mem_Iio.1 hy).le)
    · rw [ite_eq_left h.le]
      refine ((hasDerivAt_id' x).sub_const m).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact max_eq_left (sub_nonneg.2 (mem_Ioi.1 hy).le)
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_sub_mul_cdf_add_mul_gaussianPDFReal m hv x) hi

/-- The primitive `x Φ(x) + φ(x)` of the standard Gaussian distribution function tends to `0` at
`-∞`. -/
private theorem tendsto_mul_cdf_add_gaussianPDFReal_atBot :
    Tendsto (fun x ↦ x * cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_gaussianPDFReal_cocompact 0 1).mono_left atBot_le_cocompact)
    (.of_forall fun x ↦ ?_) ?_
  · have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
    have h := mul_nonneg hφ.le (one_add_mul_cdf_div_gaussianPDFReal_nonneg x)
    field_simp at h
    linarith
  · filter_upwards [eventually_le_atBot 0] with x hx
    linarith [mul_nonpos_of_nonpos_of_nonneg hx (cdf_nonneg (gaussianReal 0 1) x)]

/-- The primitive `(x - m) F(x) + v f(x)` of the distribution function `F` of `N(m, v)` tends to `0`
at `-∞`. -/
theorem tendsto_sub_mul_cdf_add_mul_gaussianPDFReal_atBot (m : ℝ) (v : ℝ≥0) :
    Tendsto (fun x ↦ (x - m) * cdf (gaussianReal m v) x + v * gaussianPDFReal m v x) atBot
      (𝓝 0) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp_rw [sub_mul_cdf_add_mul_gaussianPDFReal_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot m] with x hx
    exact (max_eq_right (sub_nonpos.2 hx)).symm
  · have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
    have hz : Tendsto (fun x ↦ (x - m) / √(v : ℝ)) atBot atBot :=
      (tendsto_atBot_add_const_right _ (-m) tendsto_id).atBot_div_const hs
    have h := (tendsto_mul_cdf_add_gaussianPDFReal_atBot.comp hz).const_mul √(v : ℝ)
    rw [mul_zero] at h
    refine h.congr fun x ↦ ?_
    rw [Function.comp_apply, cdf_gaussianReal_eq_cdf_zero_one m hv,
      gaussianPDFReal_eq_gaussianPDFReal_zero_one m v]
    have hsq : √(v : ℝ) * √(v : ℝ) = v := Real.mul_self_sqrt v.coe_nonneg
    field_simp
    linear_combination gaussianPDFReal 0 1 ((x - m) / √(v : ℝ)) * hsq

/-- The distribution function of a Gaussian law is integrable on every half-line `(-∞, a]`. -/
theorem integrableOn_Iic_cdf_gaussianReal (m : ℝ) (v : ℝ≥0) (a : ℝ) :
    IntegrableOn (cdf (gaussianReal m v)) (Iic a) := by
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto
    ((a - m) * cdf (gaussianReal m v) a + v * gaussianPDFReal m v a) a
    (fun x ↦ ((monotone_cdf _).intervalIntegrable (a := x) (b := a)).1) tendsto_id ?_
  simp only [Real.norm_of_nonneg (cdf_nonneg _ _), intervalIntegral_cdf_gaussianReal]
  simpa using (tendsto_sub_mul_cdf_add_mul_gaussianPDFReal_atBot m v).const_sub
    ((a - m) * cdf (gaussianReal m v) a + v * gaussianPDFReal m v a)

/-- The integral of the distribution function `F` of `N(m, v)` over `(-∞, a]` is
`(a - m) F(a) + v f(a)`, where `f` is the density. -/
theorem integral_Iic_cdf_gaussianReal (m : ℝ) (v : ℝ≥0) (a : ℝ) :
    ∫ x in Iic a, cdf (gaussianReal m v) x =
      (a - m) * cdf (gaussianReal m v) a + v * gaussianPDFReal m v a := by
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic a
    (integrableOn_Iic_cdf_gaussianReal m v a) tendsto_id) ?_
  simp only [intervalIntegral_cdf_gaussianReal]
  simpa using (tendsto_sub_mul_cdf_add_mul_gaussianPDFReal_atBot m v).const_sub
    ((a - m) * cdf (gaussianReal m v) a + v * gaussianPDFReal m v a)

/-- **The area between a Gaussian distribution function and one of its values.** Let `F` and `f` be
the distribution function and the density of `N(m, v)`. For `a ≤ q ≤ b`, the integral of
`|F - F(q)|` over `a..b` is `Ψ(a) + Ψ(b) - 2 Ψ(q) + F(q) (2 q - a - b)` with
`Ψ(x) = (x - m) F(x) + v f(x)`, and the terms in `q` combine to
`Ψ(a) + Ψ(b) - 2 v f(q) - (a + b - 2 m) F(q)`. -/
theorem intervalIntegral_abs_cdf_gaussianReal_sub_cdf (m : ℝ) (v : ℝ≥0) {a q b : ℝ} (haq : a ≤ q)
    (hqb : q ≤ b) :
    ∫ x in a..b, |cdf (gaussianReal m v) x - cdf (gaussianReal m v) q| =
      ((a - m) * cdf (gaussianReal m v) a + v * gaussianPDFReal m v a) +
        ((b - m) * cdf (gaussianReal m v) b + v * gaussianPDFReal m v b) -
        2 * v * gaussianPDFReal m v q - (a + b - 2 * m) * cdf (gaussianReal m v) q := by
  have hmono := monotone_cdf (gaussianReal m v)
  have hi (c d : ℝ) : IntervalIntegrable (cdf (gaussianReal m v)) volume c d :=
    hmono.intervalIntegrable
  have hiq (c d : ℝ) : IntervalIntegrable
      (fun x ↦ |cdf (gaussianReal m v) x - cdf (gaussianReal m v) q|) volume c d :=
    ((hi c d).sub intervalIntegrable_const).abs
  have h1 : ∫ x in a..q, |cdf (gaussianReal m v) x - cdf (gaussianReal m v) q| =
      ∫ x in a..q, (cdf (gaussianReal m v) q - cdf (gaussianReal m v) x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le haq] at hx
    exact (abs_of_nonpos (sub_nonpos.2 (hmono hx.2))).trans (neg_sub _ _)
  have h2 : ∫ x in q..b, |cdf (gaussianReal m v) x - cdf (gaussianReal m v) q| =
      ∫ x in q..b, (cdf (gaussianReal m v) x - cdf (gaussianReal m v) q) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hqb] at hx
    exact abs_of_nonneg (sub_nonneg.2 (hmono hx.1))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hiq a q) (hiq q b), h1, h2,
    intervalIntegral.integral_sub intervalIntegrable_const (hi _ _),
    intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const,
    intervalIntegral_cdf_gaussianReal, intervalIntegral_cdf_gaussianReal]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **The area between a constant piece of a function and a Gaussian distribution function.** Let
`F` and `f` be the distribution function and the density of `N(m, v)`. If `G` takes the value `F(q)`
at almost every point of `[a, b)`, where `a ≤ q ≤ b`, then the integral of `|G - F|` over `[a, b)`
is `Ψ(a) + Ψ(b) - 2 v f(q) - (a + b - 2 m) F(q)` with `Ψ(x) = (x - m) F(x) + v f(x)`. -/
theorem setIntegral_Ico_abs_sub_cdf_gaussianReal {m : ℝ} {v : ℝ≥0} {G : ℝ → ℝ} {a q b : ℝ}
    (haq : a ≤ q) (hqb : q ≤ b) (hG : ∀ᵐ x, x ∈ Ico a b → G x = cdf (gaussianReal m v) q) :
    ∫ x in Ico a b, |G x - cdf (gaussianReal m v) x| =
      ((a - m) * cdf (gaussianReal m v) a + v * gaussianPDFReal m v a) +
        ((b - m) * cdf (gaussianReal m v) b + v * gaussianPDFReal m v b) -
        2 * v * gaussianPDFReal m v q - (a + b - 2 * m) * cdf (gaussianReal m v) q := by
  rw [← intervalIntegral_abs_cdf_gaussianReal_sub_cdf m v haq hqb,
    intervalIntegral.integral_of_le (haq.trans hqb), integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ico (hG.mono fun x h hx ↦ ?_)
  rw [h hx, abs_sub_comm]

end TauCeti.Probability
