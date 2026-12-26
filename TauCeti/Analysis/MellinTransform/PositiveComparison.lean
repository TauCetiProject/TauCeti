/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.LogPowerKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.MeasureTheory.Integral.IntegratedCDF

/-!
# Positive Mellin comparison

For a measure `μ` carried by `(0, ∞)` with `∫ t^{-σ} dμ < ∞`, its Mellin transform
`μ̂(s) = ∫ t^{-s} dμ(t)` converges absolutely on the line `Re s = σ`. For `a < σ` and `m ≥ 2`,
Fubini and Mellin inversion for the kernel `I_{a,m}` (`TauCeti.logPowerKernel`), given by
`I_{a,m}(x) = x^{-a} (log (1/x))^{m-1} / (m-1)!` for `0 < x ≤ 1` and `I_{a,m}(x) = 0` otherwise,
give, for `x > 0`,

`(2π)⁻¹ ∫ x^{-s} (s - a)^{-m} μ̂(s) dy = ∫ I_{a,m}(x t) dμ(t)`,   `s = σ + i y`.

So the inverse Mellin transform of `(s - a)^{-m} μ̂(s)` is real and nonnegative. For `a ≥ 0` the
kernel `t ↦ I_{a,m}(x t)` is nonincreasing and convex on `(0, ∞)` and vanishes beyond `1 / x`, so
by `TauCeti.lintegral_le_lintegral_of_convexOn` these inverse transforms are ordered
like the integrated distribution functions of the measures: if
`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`, then the inverse transform for `μ`
is at most the one for `ν`.

The Mellin transform of a multiplicative convolution `μ ∗ₘ ν` is `μ̂ ν̂`
(`TauCeti.integral_cpow_neg_mconv`), and the integrated order passes to multiplicative convolutions
(`TauCeti.setLIntegral_Iio_mconv_mconv_le`). Hence the same comparison holds for
`(s - a)^{-m} ∏ⱼ μ̂ⱼ(s)` against `(s - a)^{-m} ∏ⱼ ν̂ⱼ(s)`, with `j` in a finite set, by the
one-factor case for `μ₁ ∗ₘ ⋯ ∗ₘ μₖ` and `ν₁ ∗ₘ ⋯ ∗ₘ νₖ`.

This is the positivity in Oesterlé's form of Goldfeld's effective lower bound for class numbers of
imaginary quadratic fields, where the tail of a contour integral is bounded by replacing
lattice-point counting measures with explicit comparison measures.

## Main results

* `TauCeti.mellinInv_inv_sub_pow_mul_integral_cpow_neg`: the inverse Mellin transform of
  `(s - a)^{-m} μ̂(s)` is `∫ I_{a,m}(x t) dμ(t)`.
* `TauCeti.integral_logPowerKernel_mul_le`: the comparison of the kernel integrals.
* `TauCeti.mellinInv_inv_sub_pow_mul_integral_cpow_neg_le`: the positive Mellin comparison: the
  two inverse transforms are real, nonnegative and ordered.
* `TauCeti.mellinInv_inv_sub_pow_mul_prod_integral_cpow_neg_le`: the positive Mellin comparison for
  finite products of Mellin transforms.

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

/-- The integrand of the inverse Mellin transform of `(s - a)^{-m} μ̂(s)`, after Fubini:
`(y, t) ↦ (x t)^{-s} (s - a)^{-m}` with `s = σ + i y`. It is integrable on `ℝ × (0, ∞)`. -/
private theorem integrable_cpow_mul_inv_sub_pow (hm : 2 ≤ m) (hσ : a < σ) (hx : 0 < x)
    {μ : Measure ℝ} (hμ : μ (Iic 0) = 0) (hμσ : Integrable (fun t ↦ t ^ (-σ)) μ) :
    Integrable (fun p : ℝ × ℝ ↦ ((x * p.2 : ℝ) : ℂ) ^ (-(σ + p.1 * I)) *
      ((σ + p.1 * I - a) ^ m)⁻¹) (volume.prod μ) := by
  have hline : Integrable fun y : ℝ ↦ ‖((σ + y * I - a) ^ m)⁻¹‖ :=
    (Complex.verticalIntegrable_inv_sub_pow (c := a) hm (by simpa using hσ.ne')).norm
  have hpos : ∀ᵐ p ∂((volume : Measure ℝ).prod μ), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      ((measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp)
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
measures carried by `(0, ∞)` with `∫ t^{-σ} dν < ∞`, whose integrated distribution functions
satisfy `∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T` (no moment assumption on
`μ` is needed; it follows from the one on `ν`). The inverse Mellin transforms on the line
`Re s = σ` of `(s - a)^{-m} μ̂(s)` and `(s - a)^{-m} ν̂(s)` at `x`, with `μ̂(s) = ∫ t^{-s} dμ(t)`,
are real, nonnegative and ordered in the same way (in the order of `ComplexOrder`). -/
theorem mellinInv_inv_sub_pow_mul_integral_cpow_neg_le (ha : 0 ≤ a) (hm : 2 ≤ m) (hσ : a < σ)
    (hx : 0 < x) {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) (hνσ : Integrable (fun t ↦ t ^ (-σ)) ν)
    (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t)) :
    0 ≤ mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∫ t, (t : ℂ) ^ (-s) ∂μ) x ∧
      mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∫ t, (t : ℂ) ^ (-s) ∂μ) x ≤
        mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∫ t, (t : ℂ) ^ (-s) ∂ν) x := by
  -- `t ↦ t^{-σ}` is convex on `(0, ∞)` and tends to `0`, so its integrals are ordered as well
  have hσ₀ : 0 < σ := ha.trans_lt hσ
  have hle := lintegral_le_lintegral_of_convexOn hμ hν h
    (isCompletelyMonotoneOnIoi_rpow_neg hσ₀.le).convexOn (tendsto_rpow_neg_atTop hσ₀)
  have hnn : 0 ≤ᵐ[μ] fun t ↦ t ^ (-σ) := (measure_eq_zero_iff_ae_notMem.mp hμ).mono
    fun _ ht ↦ Real.rpow_nonneg (not_le.mp ht).le _
  have hμσ : Integrable (fun t ↦ t ^ (-σ)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).mp
      (hle.trans_lt hνσ.lintegral_lt_top).ne
  rw [mellinInv_inv_sub_pow_mul_integral_cpow_neg hm hσ hx hμ hμσ,
    mellinInv_inv_sub_pow_mul_integral_cpow_neg hm hσ hx hν hνσ]
  exact ⟨zero_le_real.mpr (integral_nonneg fun _ ↦ logPowerKernel_nonneg _ _ _),
    real_le_real.mpr (integral_logPowerKernel_mul_le ha hm hμ hν h
      (integrable_logPowerKernel_mul hσ hν hνσ))⟩

/-- Finitely many pairs of measures carried by `(0, ∞)`, each in the integrated order, have
multiplicative convolutions `M`, `N` in the integrated order, whose Mellin transforms are the
products of the Mellin transforms of the factors. The empty convolution is `δ₁`. -/
private theorem exists_integral_cpow_neg_eq_prod {ι : Type*} (J : Finset ι)
    {μ ν : ι → Measure ℝ} [∀ j, SFinite (μ j)] [∀ j, SFinite (ν j)]
    (hμ : ∀ j ∈ J, μ j (Iic 0) = 0) (hν : ∀ j ∈ J, ν j (Iic 0) = 0)
    (hνσ : ∀ j ∈ J, Integrable (fun t ↦ t ^ (-σ)) (ν j))
    (h : ∀ j ∈ J, ∀ T, ∫⁻ t in Iio T, μ j (Iic t) ≤ ∫⁻ t in Iio T, ν j (Iic t)) :
    ∃ M N : Measure ℝ, SFinite M ∧ SFinite N ∧ M (Iic 0) = 0 ∧ N (Iic 0) = 0 ∧
      Integrable (fun t ↦ t ^ (-σ)) N ∧
      (∀ T, ∫⁻ t in Iio T, M (Iic t) ≤ ∫⁻ t in Iio T, N (Iic t)) ∧
      (∀ s : ℂ, ∫ t, (t : ℂ) ^ (-s) ∂M = ∏ j ∈ J, ∫ t, (t : ℂ) ^ (-s) ∂μ j) ∧
      ∀ s : ℂ, ∫ t, (t : ℂ) ^ (-s) ∂N = ∏ j ∈ J, ∫ t, (t : ℂ) ^ (-s) ∂ν j := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have hδ : Measure.dirac (1 : ℝ) (Iic 0) = 0 := by simp
    exact ⟨.dirac 1, .dirac 1, inferInstance, inferInstance, hδ, hδ,
      integrable_dirac (by simp), fun _ ↦ le_rfl, by simp, by simp⟩
  | insert i J hi ih =>
    simp only [Finset.forall_mem_insert] at hμ hν hνσ h
    obtain ⟨M, N, _, _, hM, hN, hNσ, hMN, hMs, hNs⟩ := ih hμ.2 hν.2 hνσ.2 h.2
    have hIio {κ : Measure ℝ} (hκ : κ (Iic 0) = 0) : κ (Iio 0) = 0 :=
      measure_mono_null Iio_subset_Iic_self hκ
    refine ⟨μ i ∗ₘ M, ν i ∗ₘ N, inferInstance, inferInstance,
      Measure.mconv_Iic_zero_eq_zero hμ.1 hM, Measure.mconv_Iic_zero_eq_zero hν.1 hN,
      integrable_rpow_neg_mconv (hIio hν.1) hνσ.1 hNσ,
      setLIntegral_Iio_mconv_mconv_le hM hν.1 h.1 hMN, fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [integral_cpow_neg_mconv (hIio hμ.1), hMs, Finset.prod_insert hi]
    · rw [integral_cpow_neg_mconv (hIio hν.1), hNs, Finset.prod_insert hi]

/-- **Positive Mellin comparison for finite products.** Let `a ≥ 0`, `a < σ`, `m ≥ 2` and `x > 0`,
and for `j` in a finite set `J` let `μⱼ`, `νⱼ` be measures carried by `(0, ∞)` with
`∫ t^{-σ} dνⱼ < ∞` and `∫_{t < T} μⱼ (-∞, t] dt ≤ ∫_{t < T} νⱼ (-∞, t] dt` for every `T`. Then the
inverse Mellin transforms on the line `Re s = σ` of `(s - a)^{-m} ∏ⱼ μ̂ⱼ(s)` and
`(s - a)^{-m} ∏ⱼ ν̂ⱼ(s)` at `x` are real, nonnegative and ordered in the same way (in the order of
`ComplexOrder`). For empty `J` both are the inverse transform of `(s - a)^{-m}`. -/
theorem mellinInv_inv_sub_pow_mul_prod_integral_cpow_neg_le (ha : 0 ≤ a) (hm : 2 ≤ m)
    (hσ : a < σ) (hx : 0 < x) {ι : Type*} (J : Finset ι) {μ ν : ι → Measure ℝ}
    [∀ j, SFinite (μ j)] [∀ j, SFinite (ν j)] (hμ : ∀ j ∈ J, μ j (Iic 0) = 0)
    (hν : ∀ j ∈ J, ν j (Iic 0) = 0) (hνσ : ∀ j ∈ J, Integrable (fun t ↦ t ^ (-σ)) (ν j))
    (h : ∀ j ∈ J, ∀ T, ∫⁻ t in Iio T, μ j (Iic t) ≤ ∫⁻ t in Iio T, ν j (Iic t)) :
    0 ≤ mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∏ j ∈ J, ∫ t, (t : ℂ) ^ (-s) ∂μ j) x ∧
      mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∏ j ∈ J, ∫ t, (t : ℂ) ^ (-s) ∂μ j) x ≤
        mellinInv σ (fun s ↦ ((s - a) ^ m)⁻¹ * ∏ j ∈ J, ∫ t, (t : ℂ) ^ (-s) ∂ν j) x := by
  obtain ⟨M, N, _, _, hM, hN, hNσ, hMN, hMs, hNs⟩ :=
    exists_integral_cpow_neg_eq_prod J hμ hν hνσ h
  simp_rw [← hMs, ← hNs]
  exact mellinInv_inv_sub_pow_mul_integral_cpow_neg_le ha hm hσ hx hM hN hNσ hMN

end TauCeti
