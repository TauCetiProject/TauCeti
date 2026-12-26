/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Analysis.MellinTransform.LogPowerKernel
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.MellinInversion
import TauCeti.MeasureTheory.Integral.IntegratedCDF

/-!
# Positive Mellin comparison

For a measure `μ` carried by `(0, ∞)` with `∫ t^{-σ} dμ < ∞`, its Mellin transform
`μ̂(s) = ∫ t^{-s} dμ(t)` converges absolutely on the line `Re s = σ`. For `a < σ` and `m ≥ 2`,
Fubini and Mellin inversion for the kernel `I_{a,m}(x) = x^{-a} (log (1/x))^{m-1} / (m-1)!`
(`TauCeti.logPowerKernel`) give, for `x > 0`,

`(2π)⁻¹ ∫ x^{-s} (s - a)^{-m} μ̂(s) dy = ∫ I_{a,m}(x t) dμ(t)`,   `s = σ + i y`.

So the inverse Mellin transform of `(s - a)^{-m} μ̂(s)` is real and nonnegative. For `a ≥ 0` the
kernel `t ↦ I_{a,m}(x t)` is nonincreasing and convex on `(0, ∞)` and vanishes beyond `1 / x`, so
by `TauCeti.lintegral_le_lintegral_of_convexOn` these inverse transforms are ordered
like the integrated distribution functions of the measures: if
`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`, then the inverse transform for `μ`
is at most the one for `ν`.

The Mellin transform of a multiplicative convolution `μ ∗ₘ ν` is `μ̂ ν̂`, and the integrated order
passes to multiplicative convolutions (`TauCeti.setLIntegral_Iio_mconv_mconv_le`). Hence the same
comparison holds for `(s - a)^{-m} ∏ⱼ μ̂ⱼ(s)` against `(s - a)^{-m} ∏ⱼ ν̂ⱼ(s)`, applying the results
below to `μ₁ ∗ₘ ⋯ ∗ₘ μₖ` and `ν₁ ∗ₘ ⋯ ∗ₘ νₖ`.

This is the positivity in Oesterlé's form of Goldfeld's effective lower bound for class numbers of
imaginary quadratic fields, where the tail of a contour integral is bounded by replacing
lattice-point counting measures with explicit comparison measures.

## Main results

* `TauCeti.logPowerKernel_le_mul_rpow_neg`: `I_{a,m}(x) ≤ (σ - a)^{-(m-1)} x^{-σ}` on `[0, ∞)` for
  `σ > a`.
* `TauCeti.integrable_logPowerKernel_mul`: integrability of `t ↦ I_{a,m}(x t)` against a measure
  with a convergent Mellin transform.
* `TauCeti.mellinInv_inv_sub_pow_mul_integral_cpow_neg`: the inverse Mellin transform of
  `(s - a)^{-m} μ̂(s)` is `∫ I_{a,m}(x t) dμ(t)`.
* `TauCeti.integral_logPowerKernel_mul_le`: the comparison of the kernel integrals.
* `TauCeti.mellinInv_inv_sub_pow_mul_integral_cpow_neg_le`: the positive Mellin comparison: the
  two inverse transforms are real, nonnegative and ordered.
* `TauCeti.integral_cpow_neg_mconv`: the Mellin transform of `μ ∗ₘ ν` is `μ̂ ν̂`.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984), Astérisque 121–122 (1985), 309–323, §3.3, Lemmas 1–3, pp. 315–316.
-/

public section

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology ComplexOrder

namespace TauCeti

variable {a σ x : ℝ} {m : ℕ}

/-- For `σ > a` the kernel `I_{a,m}` is at most `(σ - a)^{-(m-1)} x^{-σ}` on `[0, ∞)`. -/
theorem logPowerKernel_le_mul_rpow_neg (hσ : a < σ) (hx : 0 ≤ x) :
    logPowerKernel a m x ≤ ((σ - a) ^ (m - 1))⁻¹ * x ^ (-σ) := by
  have hε : 0 < σ - a := sub_pos.mpr hσ
  by_cases hx1 : x ∈ Ioc 0 1
  swap
  · rw [logPowerKernel_of_notMem_Ioc hx1]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _)) (Real.rpow_nonneg hx _)
  rw [logPowerKernel_of_mem_Ioc hx1]
  set y := -Real.log x
  have hy : 0 ≤ y := neg_nonneg.mpr (Real.log_nonpos hx1.1.le hx1.2)
  have hexp := Real.pow_div_factorial_le_exp (x := (σ - a) * y) (mul_nonneg hε.le hy) (m - 1)
  have hxe : Real.exp ((σ - a) * y) = x ^ (-(σ - a)) := by
    rw [Real.rpow_def_of_pos hx1.1]
    congr 1
    ring
  have hsplit : x ^ (-σ) = x ^ (-a) * x ^ (-(σ - a)) := by
    rw [← Real.rpow_add hx1.1]
    ring_nf
  -- `(σ - a)^{m-1} y^{m-1} / (m-1)! ≤ exp ((σ - a) y) = x^{a-σ}` with `y = log (1/x)`
  calc x ^ (-a) * y ^ (m - 1) / (m - 1).factorial
      = x ^ (-a) * ((σ - a) * y) ^ (m - 1) / (m - 1).factorial * ((σ - a) ^ (m - 1))⁻¹ := by
        rw [mul_pow]
        field_simp
    _ ≤ x ^ (-a) * x ^ (-(σ - a)) * ((σ - a) ^ (m - 1))⁻¹ := by
        rw [mul_div_assoc, ← hxe]
        gcongr
    _ = ((σ - a) ^ (m - 1))⁻¹ * x ^ (-σ) := by
        rw [hsplit]
        ring

/-- For `σ > a`, the function `t ↦ I_{a,m}(x t)` is integrable against every measure `μ` carried by
`(0, ∞)` with `∫ t^{-σ} dμ < ∞`. -/
theorem integrable_logPowerKernel_mul (hσ : a < σ) {μ : Measure ℝ}
    (hμ : μ (Iic 0) = 0) (hμσ : Integrable (fun t ↦ t ^ (-σ)) μ) :
    Integrable (fun t ↦ logPowerKernel a m (x * t)) μ := by
  have hpos : ∀ᵐ t ∂μ, 0 < t := (measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp
  rcases le_or_gt x 0 with hx | hx
  · -- for `x ≤ 0` the function vanishes on `(0, ∞)`
    refine (integrable_zero ℝ ℝ μ).congr ?_
    filter_upwards [hpos] with t ht
    exact (logPowerKernel_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx ht.le)).symm
  refine (hμσ.const_mul (((σ - a) ^ (m - 1))⁻¹ * x ^ (-σ))).mono'
    (measurable_logPowerKernel.comp (measurable_const_mul x)).aestronglyMeasurable ?_
  filter_upwards [hpos] with t ht
  rw [Real.norm_of_nonneg (logPowerKernel_nonneg _ _ _), mul_assoc,
    ← Real.mul_rpow hx.le ht.le]
  exact logPowerKernel_le_mul_rpow_neg hσ (mul_pos hx ht).le

/-- The integrand of the inverse Mellin transform of `(s - a)^{-m} μ̂(s)`, after Fubini:
`(y, t) ↦ (x t)^{-s} (s - a)^{-m}` with `s = σ + i y`. It is integrable on `ℝ × (0, ∞)`. -/
private theorem integrable_cpow_mul_inv_sub_pow (hm : 2 ≤ m) (hσ : a < σ) (hx : 0 < x)
    {μ : Measure ℝ} [SFinite μ] (hμ : μ (Iic 0) = 0) (hμσ : Integrable (fun t ↦ t ^ (-σ)) μ) :
    Integrable (fun p : ℝ × ℝ ↦ ((x * p.2 : ℝ) : ℂ) ^ (-(σ + p.1 * I)) *
      ((σ + p.1 * I - a) ^ m)⁻¹) (volume.prod μ) := by
  have hline : Integrable fun y : ℝ ↦ ‖((σ + y * I - a) ^ m)⁻¹‖ :=
    (Complex.verticalIntegrable_inv_sub_pow (c := a) hm (by simpa using hσ.ne')).norm
  have hpos : ∀ᵐ p ∂((volume : Measure ℝ).prod μ), 0 < p.2 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_lt measurable_const measurable_snd)).mpr
      (ae_of_all _ fun _ ↦ (measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp)
  refine (hline.mul_prod (hμσ.const_mul (x ^ (-σ)))).mono' (by fun_prop) ?_
  filter_upwards [hpos] with p hp
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (mul_pos hx hp), Real.mul_rpow hx.le hp.le]
  simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero]
  exact le_of_eq (by ring)

/-- **Inverse Mellin transform of `(s - a)^{-m} μ̂(s)`.** Let `μ` be a measure carried by `(0, ∞)`
with `∫ t^{-σ} dμ < ∞`, and let `a < σ`, `m ≥ 2` and `x > 0`. Then the inverse Mellin transform
on the line `Re s = σ` of `(s - a)^{-m} ∫ t^{-s} dμ(t)` at `x` is `∫ I_{a,m}(x t) dμ(t)`. -/
theorem mellinInv_inv_sub_pow_mul_integral_cpow_neg (hm : 2 ≤ m) (hσ : a < σ) (hx : 0 < x)
    {μ : Measure ℝ} [SFinite μ] (hμ : μ (Iic 0) = 0) (hμσ : Integrable (fun t ↦ t ^ (-σ)) μ) :
    mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∫ t, (t : ℂ) ^ (-s) ∂μ) x =
      ((∫ t, logPowerKernel a m (x * t) ∂μ : ℝ) : ℂ) := by
  set K : ℝ → ℝ → ℂ := fun y t ↦ ((x * t : ℝ) : ℂ) ^ (-(σ + y * I)) * ((σ + y * I - a) ^ m)⁻¹
  have hK := integrable_cpow_mul_inv_sub_pow hm hσ hx hμ hμσ
  have hpos : ∀ᵐ t ∂μ, 0 < t := (measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp
  -- the integrand on the line is the `μ`-integral of `K`
  have hline (y : ℝ) : (x : ℂ) ^ (-(σ + y * I)) •
      (((σ + y * I - a) ^ m)⁻¹ * ∫ t, (t : ℂ) ^ (-(σ + y * I)) ∂μ) = ∫ t, K y t ∂μ := by
    rw [smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1 with t
    simp only [K, ofReal_mul, ofReal_mul_cpow hx.le]
    ring
  -- after Fubini, each `t`-slice is the inverse Mellin transform of `(s - a)^{-m}` at `x t`
  have hslice : ∀ᵐ t ∂μ, (1 / (2 * Real.pi) : ℝ) • ∫ y, K y t =
      (logPowerKernel a m (x * t) : ℂ) := by
    filter_upwards [hpos] with t ht
    rw [← mellinInv_inv_sub_pow hm hσ (mul_pos hx ht), mellinInv]
    simp only [K, smul_eq_mul]
  rw [mellinInv]
  simp_rw [hline]
  rw [integral_integral_swap (f := K) hK, ← integral_smul, integral_congr_ae hslice]
  exact integral_ofReal

/-- **Comparison of kernel integrals.** Let `a ≥ 0` and `m ≥ 2`, and let `μ`, `ν` be measures
carried by `(0, ∞)` with `∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`. If
`t ↦ I_{a,m}(x t)` is `ν`-integrable, then `∫ I_{a,m}(x t) dμ(t) ≤ ∫ I_{a,m}(x t) dν(t)`. -/
theorem integral_logPowerKernel_mul_le (ha : 0 ≤ a) (hm : 2 ≤ m) {μ ν : Measure ℝ}
    [SFinite μ] [SFinite ν] (hμ : μ (Iic 0) = 0) (hν : ν (Iic 0) = 0)
    (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t))
    (hint : Integrable (fun t ↦ logPowerKernel a m (x * t)) ν) :
    ∫ t, logPowerKernel a m (x * t) ∂μ ≤ ∫ t, logPowerKernel a m (x * t) ∂ν := by
  set f : ℝ → ℝ := fun t ↦ logPowerKernel a m (x * t)
  rcases le_or_gt x 0 with hx | hx
  · -- for `x ≤ 0` both integrands vanish on `(0, ∞)`
    have hzero (κ : Measure ℝ) (hκ : κ (Iic 0) = 0) : ∫ t, f t ∂κ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hκ).mono fun _ ↦ not_le.mp] with t ht
      exact logPowerKernel_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx ht.le)
    rw [hzero μ hμ, hzero ν hν]
  have hconv : ConvexOn ℝ (Ioi 0) f := by
    refine ⟨convex_Ioi 0, fun u hu v hv p q hp hq hpq ↦ ?_⟩
    have := (convexOn_logPowerKernel ha hm).2 (mul_pos hx hu) (mul_pos hx hv) hp hq hpq
    simpa only [f, smul_eq_mul, mul_add, mul_left_comm x] using this
  have hlim : Tendsto f atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop x⁻¹] with t ht
    have h1 : 1 < x * t := by
      rw [← mul_inv_cancel₀ hx.ne']
      exact mul_lt_mul_of_pos_left ht hx
    exact (logPowerKernel_of_one_lt h1).symm
  have hmeas (κ : Measure ℝ) : AEStronglyMeasurable f κ :=
    (measurable_logPowerKernel.comp (measurable_const_mul x)).aestronglyMeasurable
  have hnn (κ : Measure ℝ) : 0 ≤ᵐ[κ] f := ae_of_all _ fun _ ↦ logPowerKernel_nonneg _ _ _
  rw [integral_eq_lintegral_of_nonneg_ae (hnn μ) (hmeas μ),
    integral_eq_lintegral_of_nonneg_ae (hnn ν) (hmeas ν)]
  exact ENNReal.toReal_mono hint.lintegral_lt_top.ne
    (lintegral_le_lintegral_of_convexOn hμ hν h hconv hlim)

/-- **Positive Mellin comparison.** Let `a ≥ 0`, `a < σ`, `m ≥ 2` and `x > 0`, and let `μ`, `ν` be
measures carried by `(0, ∞)` with `∫ t^{-σ} dμ < ∞` and `∫ t^{-σ} dν < ∞`, whose integrated
distribution functions satisfy `∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`.
Then the inverse Mellin transforms on the line `Re s = σ` of `(s - a)^{-m} μ̂(s)` and
`(s - a)^{-m} ν̂(s)` at `x`, with `μ̂(s) = ∫ t^{-s} dμ(t)`, are real, nonnegative and ordered in
the same way (in the order of `ComplexOrder`). -/
theorem mellinInv_inv_sub_pow_mul_integral_cpow_neg_le (ha : 0 ≤ a) (hm : 2 ≤ m) (hσ : a < σ)
    (hx : 0 < x) {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) (hμσ : Integrable (fun t ↦ t ^ (-σ)) μ)
    (hνσ : Integrable (fun t ↦ t ^ (-σ)) ν)
    (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t)) :
    0 ≤ mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∫ t, (t : ℂ) ^ (-s) ∂μ) x ∧
      mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∫ t, (t : ℂ) ^ (-s) ∂μ) x ≤
        mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∫ t, (t : ℂ) ^ (-s) ∂ν) x := by
  rw [mellinInv_inv_sub_pow_mul_integral_cpow_neg hm hσ hx hμ hμσ,
    mellinInv_inv_sub_pow_mul_integral_cpow_neg hm hσ hx hν hνσ]
  exact ⟨zero_le_real.mpr (integral_nonneg fun _ ↦ logPowerKernel_nonneg _ _ _),
    real_le_real.mpr (integral_logPowerKernel_mul_le ha hm hμ hν h
      (integrable_logPowerKernel_mul hσ hν hνσ))⟩

/-- For measures `μ`, `ν` carried by `(0, ∞)`, almost every point of `μ × ν` has positive
coordinates. -/
private theorem ae_prod_pos {μ ν : Measure ℝ} [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) : ∀ᵐ p ∂μ.prod ν, 0 < p.1 ∧ 0 < p.2 := by
  refine (Measure.ae_prod_mem_iff_ae_ae_mem (s := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).mpr ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp] with x hx
  filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hν).mono fun _ ↦ not_le.mp] with y hy
  exact ⟨hx, hy⟩

/-- If `∫ t^{-σ} dμ < ∞` and `∫ t^{-σ} dν < ∞` for measures carried by `(0, ∞)`, then
`∫ z^{-σ} d(μ ∗ₘ ν)(z) < ∞`. -/
theorem integrable_rpow_neg_mconv {μ ν : Measure ℝ} [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) (hμσ : Integrable (fun t ↦ t ^ (-σ)) μ)
    (hνσ : Integrable (fun t ↦ t ^ (-σ)) ν) :
    Integrable (fun z ↦ z ^ (-σ)) (μ ∗ₘ ν) := by
  rw [Measure.mconv, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (hμσ.mul_prod hνσ).congr ?_
  filter_upwards [ae_prod_pos hμ hν] with p hp
  simp only [Function.comp_apply, Real.mul_rpow hp.1.le hp.2.le]

/-- **The Mellin transform of a multiplicative convolution.** For measures `μ`, `ν` carried by
`(0, ∞)` with `∫ t^{-σ} dμ < ∞` and `∫ t^{-σ} dν < ∞`, and `Re s = σ`,
`∫ z^{-s} d(μ ∗ₘ ν)(z) = ∫ t^{-s} dμ(t) · ∫ t^{-s} dν(t)`. -/
theorem integral_cpow_neg_mconv {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) (hμσ : Integrable (fun t ↦ t ^ (-σ)) μ)
    (hνσ : Integrable (fun t ↦ t ^ (-σ)) ν) {s : ℂ} (hs : s.re = σ) :
    ∫ z, (z : ℂ) ^ (-s) ∂(μ ∗ₘ ν) = (∫ t, (t : ℂ) ^ (-s) ∂μ) * ∫ t, (t : ℂ) ^ (-s) ∂ν := by
  have hint : Integrable (fun z : ℝ ↦ (z : ℂ) ^ (-s)) (μ ∗ₘ ν) := by
    refine (integrable_rpow_neg_mconv hμ hν hμσ hνσ).mono'
      ((measurable_ofReal.pow_const (-s)).aestronglyMeasurable) ?_
    filter_upwards [(measure_eq_zero_iff_ae_notMem.mp (mconv_Iic_zero_eq_zero hμ hν)).mono
      fun _ ↦ not_le.mp] with z hz
    rw [norm_cpow_eq_rpow_re_of_pos hz, neg_re, hs]
  rw [integral_mconv hint, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp] with t ht
  simp only [ofReal_mul, ofReal_mul_cpow ht.le, integral_const_mul]

end TauCeti
