/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of the standard Gaussian distribution function

Let `Φ` and `φ` be the distribution function and the density of the standard Gaussian law. The
function `x Φ(x) + φ(x)` is the primitive of `Φ` that vanishes at `-∞`. This gives the integral of
`Φ` over a half-line `(-∞, a]`, and the area between `Φ` and a constant level `Φ(q)` over an
interval that contains `q`.

These areas enter the `1`-Wasserstein distance from the standard Gaussian law to a law with finite
support, which is the area between the two distribution functions
(`TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub`). The distribution function of the
finitely supported law is constant between consecutive atoms. On an interval where `Φ` crosses that constant
level, the area is that of the second kind, with `q` the crossing point. On an interval without a
crossing, the difference has a fixed sign, and the area comes from the integral of `Φ`.

## Main results

* `TauCeti.Probability.hasDerivAt_mul_cdf_add_gaussianPDFReal`: `(x Φ(x) + φ(x))′ = Φ(x)`.
* `TauCeti.Probability.integral_Iic_cdf_gaussianReal`: `∫_{-∞}^a Φ = a Φ(a) + φ(a)`.
* `TauCeti.Probability.intervalIntegral_cdf_gaussianReal`: the integral of `Φ` over `a..b`.
* `TauCeti.Probability.intervalIntegral_abs_cdf_gaussianReal_sub_cdf`: the integral of
  `|Φ - Φ(q)|` over `a..b` for `a ≤ q ≤ b`.
* `TauCeti.Probability.integrableOn_Ico_sub_cdf_gaussianReal` and
  `TauCeti.Probability.setIntegral_Ico_abs_sub_cdf_gaussianReal`: the integrability of `F - Φ`, and
  the integral of `|F - Φ|`, over an interval `[a, b)` where `F` is constant.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti.Probability

/-- The function `x Φ(x) + φ(x)` is a primitive of the standard Gaussian distribution function
`Φ`. -/
theorem hasDerivAt_mul_cdf_add_gaussianPDFReal (x : ℝ) :
    HasDerivAt (fun x ↦ x * cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x)
      (cdf (gaussianReal 0 1) x) x := by
  refine (((hasDerivAt_id' x).fun_mul (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)).fun_add
    (hasDerivAt_gaussianPDFReal 0 1 x)).congr_deriv ?_
  simp

/-- The integral of the standard Gaussian distribution function `Φ` over `a..b` is the increment of
`x Φ(x) + φ(x)`. -/
theorem intervalIntegral_cdf_gaussianReal (a b : ℝ) :
    ∫ x in a..b, cdf (gaussianReal 0 1) x =
      (b * cdf (gaussianReal 0 1) b + gaussianPDFReal 0 1 b) -
        (a * cdf (gaussianReal 0 1) a + gaussianPDFReal 0 1 a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_mul_cdf_add_gaussianPDFReal x)
    (monotone_cdf (gaussianReal 0 1)).intervalIntegrable

/-- The primitive `x Φ(x) + φ(x)` of the standard Gaussian distribution function tends to `0` at
`-∞`. -/
theorem tendsto_mul_cdf_add_gaussianPDFReal_atBot :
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

/-- The standard Gaussian distribution function is integrable on every half-line `(-∞, a]`. -/
theorem integrableOn_Iic_cdf_gaussianReal (a : ℝ) :
    IntegrableOn (cdf (gaussianReal 0 1)) (Iic a) := by
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto
    (a * cdf (gaussianReal 0 1) a + gaussianPDFReal 0 1 a) a
    (fun x ↦ ((monotone_cdf _).intervalIntegrable (a := x) (b := a)).1) tendsto_id ?_
  simp only [Real.norm_of_nonneg (cdf_nonneg _ _), intervalIntegral_cdf_gaussianReal]
  simpa using tendsto_mul_cdf_add_gaussianPDFReal_atBot.const_sub
    (a * cdf (gaussianReal 0 1) a + gaussianPDFReal 0 1 a)

/-- The integral of the standard Gaussian distribution function `Φ` over `(-∞, a]` is
`a Φ(a) + φ(a)`. -/
theorem integral_Iic_cdf_gaussianReal (a : ℝ) :
    ∫ x in Iic a, cdf (gaussianReal 0 1) x =
      a * cdf (gaussianReal 0 1) a + gaussianPDFReal 0 1 a := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hasDerivAt_mul_cdf_add_gaussianPDFReal x) (integrableOn_Iic_cdf_gaussianReal a)
    tendsto_mul_cdf_add_gaussianPDFReal_atBot, sub_zero]

/-- **The area between the standard Gaussian distribution function and one of its values.** For
`a ≤ q ≤ b`, the integral of `|Φ - Φ(q)|` over `a..b` is
`Ψ(a) + Ψ(b) - 2 Ψ(q) + Φ(q) (2 q - a - b)` with `Ψ(x) = x Φ(x) + φ(x)`, and the terms in `q`
combine to `Ψ(a) + Ψ(b) - 2 φ(q) - (a + b) Φ(q)`. -/
theorem intervalIntegral_abs_cdf_gaussianReal_sub_cdf {a q b : ℝ} (haq : a ≤ q) (hqb : q ≤ b) :
    ∫ x in a..b, |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) q| =
      (a * cdf (gaussianReal 0 1) a + gaussianPDFReal 0 1 a) +
        (b * cdf (gaussianReal 0 1) b + gaussianPDFReal 0 1 b) -
        2 * gaussianPDFReal 0 1 q - (a + b) * cdf (gaussianReal 0 1) q := by
  have hmono := monotone_cdf (gaussianReal 0 1)
  have hi (c d : ℝ) : IntervalIntegrable (cdf (gaussianReal 0 1)) volume c d :=
    hmono.intervalIntegrable
  have hiq (c d : ℝ) : IntervalIntegrable
      (fun x ↦ |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) q|) volume c d :=
    ((hi c d).sub intervalIntegrable_const).abs
  have h1 : ∫ x in a..q, |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) q| =
      ∫ x in a..q, (cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le haq] at hx
    exact (abs_of_nonpos (sub_nonpos.2 (hmono hx.2))).trans (neg_sub _ _)
  have h2 : ∫ x in q..b, |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) q| =
      ∫ x in q..b, (cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) q) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hqb] at hx
    exact abs_of_nonneg (sub_nonneg.2 (hmono hx.1))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hiq a q) (hiq q b), h1, h2,
    intervalIntegral.integral_sub intervalIntegrable_const (hi _ _),
    intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const,
    intervalIntegral_cdf_gaussianReal, intervalIntegral_cdf_gaussianReal]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The difference between a function `F` that is constant on `[a, b)` and the standard Gaussian
distribution function is integrable on `[a, b)`. -/
theorem integrableOn_Ico_sub_cdf_gaussianReal {F : ℝ → ℝ} {a b c : ℝ}
    (hF : ∀ x ∈ Ico a b, F x = c) :
    IntegrableOn (fun x ↦ F x - cdf (gaussianReal 0 1) x) (Ico a b) := by
  refine IntegrableOn.congr_fun (f := fun x ↦ c - cdf (gaussianReal 0 1) x) ?_
    (fun x hx ↦ by simp only [hF x hx]) measurableSet_Ico
  exact (integrableOn_const (by simp)).sub
    ((integrableOn_Iic_cdf_gaussianReal b).mono_set fun x hx ↦ hx.2.le)

/-- **The area between a constant piece of a function and the standard Gaussian distribution
function.** If `F` takes the value `Φ(q)` on `[a, b)`, where `a ≤ q ≤ b`, then the integral of
`|F - Φ|` over `[a, b)` is `Ψ(a) + Ψ(b) - 2 φ(q) - (a + b) Φ(q)` with `Ψ(x) = x Φ(x) + φ(x)`. -/
theorem setIntegral_Ico_abs_sub_cdf_gaussianReal {F : ℝ → ℝ} {a q b : ℝ} (haq : a ≤ q)
    (hqb : q ≤ b) (hF : ∀ x ∈ Ico a b, F x = cdf (gaussianReal 0 1) q) :
    ∫ x in Ico a b, |F x - cdf (gaussianReal 0 1) x| =
      (a * cdf (gaussianReal 0 1) a + gaussianPDFReal 0 1 a) +
        (b * cdf (gaussianReal 0 1) b + gaussianPDFReal 0 1 b) -
        2 * gaussianPDFReal 0 1 q - (a + b) * cdf (gaussianReal 0 1) q := by
  rw [← intervalIntegral_abs_cdf_gaussianReal_sub_cdf haq hqb,
    intervalIntegral.integral_of_le (haq.trans hqb), integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
  simp only [hF x hx, abs_sub_comm]

end TauCeti.Probability
