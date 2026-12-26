/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.Limits
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.DoubleTruncation
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Trigonometric
import TauCeti.Analysis.SpecialFunctions.Integrals.SincSq
import TauCeti.Analysis.SpecialFunctions.SineIntegral
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.SymmetricAnnulus

/-!
# Elementary Hilbert transform pairs

This file computes the pointwise Hilbert transform `H f (x) = π⁻¹ p.v. ∫ f(y) / (x - y) dy` of
some elementary functions, as statements `TauCeti.HasHilbertTransformAt` about the principal value
at a given point:

| `f (t)` | `H f (x)` | |
| --- | --- | --- |
| `c 1_{[a, b]}(t)` | `π⁻¹ log (|x - a| / |x - b|) c` | `x ≠ a`, `x ≠ b` |
| `sin (a t) / (a t)` | `(1 - cos (a x)) / (a x)` | `a > 0` |
| `(t - z)⁻¹` | `i sign (Im z) (x - z)⁻¹` | `Im z ≠ 0` |
| `b / (t² + b²)` | `x / (x² + b²)` | `b > 0` |
| `t / (t² + b²)` | `-b / (x² + b²)` | `b > 0` |

The truncated integrals of an indicator do not depend on `ε` once `ε` is at most the distance from
`x` to the endpoints (`TauCeti.hilbertTruncated_indicator_Icc`). The sinc function and the Cauchy
kernel `t ↦ (t - z)⁻¹` have the form `p (t) / (t - z)` with `z = 0` and `p` a sine, or with `p`
constant. The partial fraction identity

`1 / (t (x - t - z)) = (x - z)⁻¹ (1 / t + 1 / (x - t - z))`

reduces their transforms to those of `p`, which exist as limits over two cutoffs, and to
convergent symmetric integrals. The two real rational pairs are the imaginary and real parts of
the pair for the Cauchy kernel at `z = b i`.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Example 5.1.3.
* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, §3.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {ε x : ℝ}

/-! ### The indicator of an interval -/

private theorem intervalIntegrable_indicator_inv (hε : 0 < ε) (a b : ℝ) :
    IntervalIntegrable ({t : ℝ | ε < |t|}.indicator (·⁻¹)) volume a b := by
  refine (intervalIntegrable_const (c := ε⁻¹)).mono_fun
    ((measurable_inv.indicator (measurableSet_lt measurable_const
      (by fun_prop))).aestronglyMeasurable) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
  dsimp only
  by_cases ht : t ∈ {t : ℝ | ε < |t|}
  · rw [indicator_of_mem ht, norm_inv, Real.norm_eq_abs]
    exact inv_anti₀ hε (le_of_lt ht)
  · rw [indicator_of_notMem ht, norm_zero]
    exact inv_nonneg.2 hε.le

/-- The integral from `0` of the truncated reciprocal. -/
private theorem integral_indicator_inv {u : ℝ} (hε : 0 < ε) (hu : ε ≤ |u|) :
    ∫ t in (0 : ℝ)..u, {t : ℝ | ε < |t|}.indicator (·⁻¹) t = Real.log (|u| / ε) := by
  -- The integrand is odd, so its primitive from `0` is even.
  wlog hu₀ : 0 ≤ u generalizing u
  · have h := this (u := -u) (by rwa [abs_neg]) (by linarith)
    have hodd (t : ℝ) : {t : ℝ | ε < |t|}.indicator (·⁻¹) (-t) =
        -{t : ℝ | ε < |t|}.indicator (·⁻¹) t := by
      by_cases ht : ε < |t| <;> simp [ht]
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := u)
      ({t : ℝ | ε < |t|}.indicator (·⁻¹))
    simp only [hodd, intervalIntegral.integral_neg, neg_zero] at hneg
    rw [intervalIntegral.integral_symm 0 (-u), neg_inj, h, abs_neg] at hneg
    exact hneg
  rw [abs_of_nonneg hu₀] at hu ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_indicator_inv hε 0 ε) (intervalIntegrable_indicator_inv hε ε u),
    ← integral_inv_of_pos hε (hε.trans_le hu)]
  have h₁ : ∫ t in (0 : ℝ)..ε, {t : ℝ | ε < |t|}.indicator (·⁻¹) t = 0 := by
    refine intervalIntegral.integral_zero_ae (.of_forall fun t ht ↦ indicator_of_notMem ?_ _)
    rw [uIoc_of_le hε.le] at ht
    simpa [abs_of_pos ht.1] using ht.2
  have h₂ : ∫ t in ε..u, {t : ℝ | ε < |t|}.indicator (·⁻¹) t = ∫ t in ε..u, t⁻¹ := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ indicator_of_mem ?_ _)
    rw [uIoc_of_le hu] at ht
    exact ht.1.trans_le (le_abs_self t)
  rw [h₁, h₂, zero_add]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ}

/-- **The truncated Hilbert transform of the indicator of an interval** does not depend on the
truncation `ε`, once `ε` is at most the distance from `x` to each endpoint. -/
theorem hilbertTruncated_indicator_Icc (hab : a ≤ b) (hε : 0 < ε) (ha : ε ≤ |x - a|)
    (hb : ε ≤ |x - b|) (c : E) :
    hilbertTruncated ((Icc a b).indicator fun _ ↦ c) ε x =
      (Real.pi⁻¹ * Real.log (|x - a| / |x - b|)) • c := by
  have hmeas : MeasurableSet {y : ℝ | ε < |x - y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hfun : ({y : ℝ | ε < |x - y|}.indicator fun y ↦
      (x - y)⁻¹ • (Icc a b).indicator (fun _ ↦ c) y) = (Icc a b).indicator fun y ↦
        {t : ℝ | ε < |t|}.indicator (·⁻¹) (x - y) • c := by
    ext y
    by_cases h₁ : y ∈ Icc a b <;> by_cases h₂ : ε < |x - y| <;> simp [h₁, h₂]
  have hint := intervalIntegrable_indicator_inv hε
  rw [hilbertTruncated_def, ← integral_indicator hmeas, hfun, integral_indicator measurableSet_Icc,
    integral_smul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left ({t : ℝ | ε < |t|}.indicator (·⁻¹)),
    ← intervalIntegral.integral_interval_sub_left (hint 0 _) (hint 0 _),
    integral_indicator_inv hε ha, integral_indicator_inv hε hb, smul_smul]
  have ha₀ := hε.trans_le ha
  have hb₀ := hε.trans_le hb
  rw [Real.log_div ha₀.ne' hε.ne', Real.log_div hb₀.ne' hε.ne', Real.log_div ha₀.ne' hb₀.ne',
    sub_sub_sub_cancel_right]

/-- **The Hilbert transform of the indicator of an interval** is `π⁻¹ log (|x - a| / |x - b|)` at
every point other than the endpoints, inside the interval as well as outside. -/
theorem hasHilbertTransformAt_indicator_Icc (hab : a ≤ b) (ha : x ≠ a) (hb : x ≠ b) (c : E) :
    HasHilbertTransformAt ((Icc a b).indicator fun _ ↦ c)
      ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|)) • c) x := by
  rw [hasHilbertTransformAt_iff_tendsto]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (abs_pos.2 (sub_ne_zero.2 ha))
    (abs_pos.2 (sub_ne_zero.2 hb)))] with ε hε
  exact (hilbertTruncated_indicator_Icc hab hε.1 (hε.2.le.trans (min_le_left _ _))
    (hε.2.le.trans (min_le_right _ _)) c).symm

/-! ### Pairs from partial fractions -/

/-- If `f (x - t) / (π t)` splits as a multiple of `p t / (π t) + q t`, then the Hilbert transform
of `f` at `x` is that multiple of the sum of the principal value of `p t / (π t)` and the limit
of the symmetric integrals of `q`. -/
private theorem hasHilbertTransformAt_of_partialFraction {𝕜 : Type*} [RCLike 𝕜] {f p q : ℝ → 𝕜}
    {c P Q : 𝕜} (hf : MemLp f 2) (hp : Continuous p) (hq : Continuous q)
    (hfpq : ∀ t ≠ 0, (Real.pi * t)⁻¹ • f (x - t) = c * ((Real.pi * t)⁻¹ • p t + q t))
    (hP : Tendsto (fun r : ℝ × ℝ ↦ ∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2},
      (Real.pi * t)⁻¹ • p t) (𝓝[>] 0 ×ˢ atTop) (𝓝 P))
    (hQ : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, q t) atTop (𝓝 Q)) :
    HasHilbertTransformAt f (c * (P + Q)) x := by
  rw [hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      integrableOn_inv_sub_smul_of_memLp one_le_two ENNReal.ofNat_ne_top hf x hε)]
  refine ((hP.add (tendsto_setIntegral_lt_abs_lt hq.locallyIntegrable hQ)).const_mul c).congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with r hr
  have hr₀ : 0 < r.1 := hr.1
  have hsub : {t : ℝ | r.1 < |t| ∧ |t| < r.2} ⊆ {t : ℝ | r.1 ≤ |t| ∧ |t| ≤ r.2} :=
    fun t ht ↦ ⟨ht.1.le, ht.2.le⟩
  have hIcc : {t : ℝ | r.1 ≤ |t| ∧ |t| ≤ r.2} ⊆ Icc (-r.2) r.2 := fun t ht ↦ abs_le.1 ht.2
  rw [← integral_add ((integrableOn_hilbertKernel_smul hr₀
      (hp.integrableOn_Icc.mono_set hIcc)).mono_set hsub)
    (hq.integrableOn_Icc.mono_set (hsub.trans hIcc)), ← integral_const_mul]
  have hmeas : MeasurableSet {t : ℝ | r.1 < |t| ∧ |t| < r.2} :=
    (measurableSet_lt (f := fun _ ↦ r.1) (g := fun t : ℝ ↦ |t|) (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun t : ℝ ↦ |t|) (g := fun _ ↦ r.2) (by fun_prop) (by fun_prop))
  refine setIntegral_congr_fun hmeas fun t ht ↦ (hfpq t ?_).symm
  exact abs_pos.1 (hr₀.trans ht.1)

/-! ### The sinc function -/

/-- The symmetric integrals of a translated and dilated sinc function converge; the factor `a / π`
normalizes the limit to `1`. -/
private theorem tendsto_integral_sinc_mul_sub (ha : 0 < a) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, Real.pi⁻¹ * (a * Real.sinc (a * (x - t)))) atTop
      (𝓝 1) := by
  have hint (R : ℝ) : ∫ t in (-R)..R, Real.pi⁻¹ * (a * Real.sinc (a * (x - t))) =
      Real.pi⁻¹ * (Real.sineIntegral (a * (x + R)) - Real.sineIntegral (a * (x - R))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s ↦ Real.sinc (a * s)),
      intervalIntegral.mul_integral_comp_mul_left, Real.integral_sinc_eq_sub, sub_neg_eq_add]
  have htop : Tendsto (fun R : ℝ ↦ a * (x + R)) atTop atTop :=
    (tendsto_atTop_add_const_left _ x tendsto_id).const_mul_atTop ha
  have hbot : Tendsto (fun R : ℝ ↦ a * (x - R)) atTop atBot :=
    (tendsto_atBot_add_const_left _ x tendsto_neg_atTop_atBot).const_mul_atBot ha
  have hSi : Tendsto Real.sineIntegral atTop (𝓝 (Real.pi / 2)) := by
    simpa using Real.tendsto_sineIntegral_mul_atTop 1
  simp only [hint]
  have h := ((hSi.comp htop).sub
    (Real.tendsto_sineIntegral_atBot.comp hbot)).const_mul Real.pi⁻¹
  have hπ : Real.pi⁻¹ * (Real.pi / 2 - -(Real.pi / 2)) = 1 := by
    field_simp
    ring
  rwa [hπ] at h

/-- **The Hilbert transform of the sinc function**: `H [sin (a ·) / (a ·)] (x)` is
`(1 - cos (a x)) / (a x)` for `a > 0`. At `x = 0` this reads `0`, by the convention for division
by zero, and that is the value of the principal value there. -/
theorem hasHilbertTransformAt_sinc_mul (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAt (fun t ↦ Real.sinc (a * t)) ((1 - Real.cos (a * x)) / (a * x)) x := by
  have hcont : Continuous fun t : ℝ ↦ Real.sinc (a * t) := by fun_prop
  have hmem : MemLp (fun t : ℝ ↦ Real.sinc (a * t)) 2 :=
    (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2
      (integrable_sinc_sq.comp_mul_left' ha.ne')
  rcases eq_or_ne x 0 with rfl | hx
  · -- The sinc function is even, so its truncated integrals at `0` vanish.
    have h (ε : ℝ) : hilbertTruncated (fun t ↦ Real.sinc (a * t)) ε 0 = 0 := by
      rw [hilbertTruncated_eq_integral_hilbertKernel]
      refine setIntegral_eq_zero_of_odd (by ext; simp) (.of_forall fun t ↦ ?_)
      simp
    simp [hasHilbertTransformAt_iff_tendsto, h]
  have hvalue : (1 - Real.cos (a * x)) / (a * x) =
      (a * x)⁻¹ * (-(Real.sign a * Real.cos (a * x)) + 1) := by
    rw [Real.sign_of_pos ha]
    ring
  rw [hvalue]
  refine hasHilbertTransformAt_of_partialFraction (p := fun t ↦ Real.sin (a * (x - t))) hmem
    (by fun_prop) (by fun_prop) (fun t ht ↦ ?_) (tendsto_integral_hilbertKernel_smul_sin a x)
    (tendsto_integral_sinc_mul_sub ha x)
  simp only [smul_eq_mul]
  have ha₀ := ha.ne'
  rcases eq_or_ne (x - t) 0 with hxt | hxt
  · obtain rfl : x = t := sub_eq_zero.1 hxt
    simp only [sub_self, mul_zero, Real.sinc_zero, Real.sin_zero]
    field_simp
    ring
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ha₀ hxt)]
    field_simp
    ring

/-! ### The Cauchy kernel -/

section CauchyKernel

open Complex

private theorem ofReal_sub_ne_zero {z : ℂ} (hz : z.im ≠ 0) (s : ℝ) : (s : ℂ) - z ≠ 0 := fun h ↦
  hz (by simpa using congrArg Complex.im h)

/-- Taking the factor `R` out of the logarithms in the symmetric integral of the Cauchy kernel over
`[-R, R]` leaves logarithms near the points `1` and `-1`. -/
private theorem integral_inv_ofReal_sub_eq_log_sub_log {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) {R : ℝ}
    (hR : 0 < R) : ∫ t in (-R)..R, (((x - t : ℝ) : ℂ) - z)⁻¹ =
      log (1 + (x - z) / R) - log (-1 + (x - z) / R) := by
  have hcont : Continuous fun s : ℝ ↦ ((s : ℂ) - z)⁻¹ :=
    (by fun_prop : Continuous fun s : ℝ ↦ (s : ℂ) - z).inv₀ (ofReal_sub_ne_zero hz)
  have hderiv (s : ℝ) : HasDerivAt (fun s : ℝ ↦ log ((s : ℂ) - z)) ((s : ℂ) - z)⁻¹ s := by
    have h : HasDerivAt (fun w : ℂ ↦ w - z) 1 (s : ℂ) := (hasDerivAt_id _).sub_const z
    simpa using (h.clog (mem_slitPlane_iff.2 (.inr (by simpa using hz)))).comp_ofReal
  have hR₀ : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have h (σ : ℝ) : log (((x + σ * R : ℝ) : ℂ) - z) = Real.log R + log (σ + (x - z) / R) := by
    rw [← log_ofReal_mul hR]
    · congr 1
      push_cast
      field_simp
      ring
    · exact fun h0 ↦ hz (by simpa [div_ofReal_im, hR.ne'] using congrArg Complex.im h0)
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable _ _)]
  have h₁ := h 1
  have h₂ := h (-1)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, ofReal_one, ofReal_neg] at h₁ h₂
  rw [sub_neg_eq_add, h₁, h₂]
  ring

/-- The symmetric integrals of the Cauchy kernel converge to `π i sign (Im z)`. -/
private theorem tendsto_integral_inv_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, (((x - t : ℝ) : ℂ) - z)⁻¹) atTop
      (𝓝 (Real.pi * I * Real.sign z.im)) := by
  have hw : Tendsto (fun R : ℝ ↦ ((x : ℂ) - z) / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).const_mul ((x : ℂ) - z)
  have hone : Tendsto (fun R : ℝ ↦ log (1 + ((x : ℂ) - z) / R)) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ ↦ 1 + ((x : ℂ) - z) / R) atTop (𝓝 1) := by
      simpa using hw.const_add 1
    simpa [Function.comp_def] using (continuousAt_clog one_mem_slitPlane).tendsto.comp h
  have hneg : Tendsto (fun R : ℝ ↦ -1 + ((x : ℂ) - z) / R) atTop (𝓝 (-1)) := by
    simpa using hw.const_add (-1)
  have hneg_im (R : ℝ) : (-1 + ((x : ℂ) - z) / R).im = -z.im / R := by simp [div_ofReal_im]
  have hlim : Tendsto (fun R : ℝ ↦ log (-1 + ((x : ℂ) - z) / R)) atTop
      (𝓝 (-(Real.pi * I * Real.sign z.im))) := by
    rcases hz.lt_or_gt with hz | hz
    · have h := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1) (by simp)
        (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨hneg, ?_⟩)
      · simpa [Function.comp_def, Real.sign_of_neg hz] using h
      · filter_upwards [eventually_gt_atTop 0] with R hR
        exact (hneg_im R).symm ▸ (div_pos (neg_pos.2 hz) hR).le
    · have h := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp)
        (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨hneg, ?_⟩)
      · simpa [Function.comp_def, Real.sign_of_pos hz] using h
      · filter_upwards [eventually_gt_atTop 0] with R hR
        exact (hneg_im R).symm ▸ div_neg_of_neg_of_pos (neg_neg_iff_pos.2 hz) hR
  have h := hone.sub hlim
  rw [zero_sub, neg_neg] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun R hR ↦ ?_)
  exact (integral_inv_ofReal_sub_eq_log_sub_log hz x hR).symm

/-- **The Hilbert transform of the Cauchy kernel**: for `z` off the real axis, the Hilbert
transform of `t ↦ (t - z)⁻¹` is `i sign (Im z)` times the same function. -/
theorem hasHilbertTransformAt_inv_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) (I * Real.sign z.im * ((x : ℂ) - z)⁻¹)
      x := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hvalue : I * Real.sign z.im * ((x : ℂ) - z)⁻¹ =
      ((x : ℂ) - z)⁻¹ * (0 + (Real.pi : ℂ)⁻¹ * (Real.pi * I * Real.sign z.im)) := by
    field_simp
    ring
  rw [hvalue]
  refine hasHilbertTransformAt_of_partialFraction (p := fun _ ↦ 1)
    (q := fun t ↦ (Real.pi : ℂ)⁻¹ * (((x - t : ℝ) : ℂ) - z)⁻¹) (memLp_inv_ofReal_sub hz)
    continuous_const (continuous_const.mul ((by fun_prop :
      Continuous fun t : ℝ ↦ ((x - t : ℝ) : ℂ) - z).inv₀ fun t ↦ ofReal_sub_ne_zero hz _))
    (fun t ht ↦ ?_) ?_ ?_
  · have h₁ := ofReal_sub_ne_zero hz x
    have h₂ := ofReal_sub_ne_zero hz (x - t)
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
    simp only [real_smul, ofReal_inv, ofReal_mul]
    push_cast at h₂ ⊢
    field_simp
    ring
  · simp only [integral_hilbertKernel_smul_const, tendsto_const_nhds]
  · simpa only [intervalIntegral.integral_const_mul] using
      (tendsto_integral_inv_ofReal_sub hz x).const_mul (Real.pi : ℂ)⁻¹

/-- The pair for the Cauchy kernel at `z = b i`, `b > 0`, under a real-linear functional. -/
private theorem hasHilbertTransformAt_clm_inv_ofReal_sub (hb : 0 < b) (x : ℝ) (A : ℂ →L[ℝ] ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ A ((t : ℂ) - b * I)⁻¹) (A (I * ((x : ℂ) - b * I)⁻¹)) x := by
  have hz : ((b : ℂ) * I).im ≠ 0 := by simpa using hb.ne'
  have h := (hasHilbertTransformAt_inv_ofReal_sub hz x).continuousLinearMap_comp
    (eventually_nhdsWithin_of_forall fun ε hε ↦ integrableOn_inv_sub_smul_of_memLp one_le_two
      ENNReal.ofNat_ne_top (memLp_inv_ofReal_sub hz) x hε) A
  simpa [Real.sign_of_pos hb] using h

private theorem re_inv_ofReal_sub_mul_I (t b : ℝ) :
    (((t : ℂ) - b * I)⁻¹).re = t / (t ^ 2 + b ^ 2) := by
  rw [inv_ofReal_sub_ofReal_mul_I, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

private theorem im_inv_ofReal_sub_mul_I (t b : ℝ) :
    (((t : ℂ) - b * I)⁻¹).im = b / (t ^ 2 + b ^ 2) := by
  rw [inv_ofReal_sub_ofReal_mul_I, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

/-- **The Hilbert transform of `b / (t² + b²)`** is `x / (x² + b²)`, for `b > 0`. -/
theorem hasHilbertTransformAt_div_sq_add_sq (hb : 0 < b) (x : ℝ) :
    HasHilbertTransformAt (fun t ↦ b / (t ^ 2 + b ^ 2)) (x / (x ^ 2 + b ^ 2)) x := by
  simpa only [imCLM_apply, I_mul_im, re_inv_ofReal_sub_mul_I, im_inv_ofReal_sub_mul_I] using
    hasHilbertTransformAt_clm_inv_ofReal_sub hb x imCLM

/-- **The Hilbert transform of `t / (t² + b²)`** is `-b / (x² + b²)`, for `b > 0`. -/
theorem hasHilbertTransformAt_id_div_sq_add_sq (hb : 0 < b) (x : ℝ) :
    HasHilbertTransformAt (fun t ↦ t / (t ^ 2 + b ^ 2)) (-b / (x ^ 2 + b ^ 2)) x := by
  simpa only [reCLM_apply, I_mul_re, re_inv_ofReal_sub_mul_I, im_inv_ofReal_sub_mul_I,
    neg_div] using hasHilbertTransformAt_clm_inv_ofReal_sub hb x reCLM

end CauchyKernel

end TauCeti
