/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Bounds for the sine integral

This file defines the sine integral `Si x = ∫_0^x sin t / t dt` and proves the explicit bounds
used to truncate Dirichlet-kernel integrals:

* `Si` is odd and continuous, with derivative `sinc`, and tends to `-π / 2` at `-∞`;
* `|Si x| ≤ Si π` for every real `x`, the first maximum of `Si` being its global maximum;
* `(cos x - 1) / x ≤ π / 2 - Si x ≤ (1 + cos x) / x` for `x > 0`, so `|π / 2 - Si x| ≤ 2 / x`
  and symmetrically `|Si u - (π / 2) sign u| ≤ 2 / |u|` for all real `u`;
* `|∫_a^b sin (T v) / v dv| ≤ 2 Si π` for all real `a`, `b` and `T`, and the `L¹` bound
  `∫_{-T}^{T} |sin (ρ t) / t| dt ≤ 2 (1 + log (ρ T))` for `1 ≤ ρ T`;
* the truncated Fourier–sine kernel evaluates in terms of `Si`, approximating the indicator
  `1_{|γ| < ρ}` with error `4 / (π T ||γ| - ρ|)` for `0 ≤ ρ`, `0 < T`, and `|γ| ≠ ρ`.

The two-sided tail bound comes from two monotone comparison functions on `(0, ∞)`:
`Si x + (cos x - 1) / x` has derivative `(1 - cos x) / x² ≥ 0` and `Si x + (cos x + 1) / x` has
derivative `-(1 + cos x) / x² ≤ 0`. This is the integration by parts
`∫_x^R sin t / t dt = cos x / x - cos R / R - ∫_x^R cos t / t² dt` in monotone form. Letting
`R → ∞` against the Dirichlet integral `Si R → π / 2`, which is
`TauCeti.Contour.tendsto_integral_sinc_atTop` after unfolding `sineIntegral`, gives the tail
bound. On `[0, π]` the integrand is nonnegative, and beyond `π` the second comparison function is
bounded by its value `Si π` at `π`, which gives the global maximum.

## Main declarations

* `Real.sineIntegral`: the sine integral `Si x = ∫_0^x sinc t dt`.
* `Real.integral_sin_div_eq_sub`: `∫_a^b sin t / t dt = Si b - Si a`.
* `Real.tendsto_sineIntegral_mul_atTop`: `Si (T * u) → (π / 2) * sign u` as `T → ∞`.
* `Real.tendsto_integral_sinc_mul_sub`: `∫_{-R}^R sinc (a (x - t)) dt → π / |a|` as `R → ∞`, for
  `a ≠ 0`.
* `Real.abs_sineIntegral_le`: `|Si x| ≤ Si π`.
* `Real.abs_sineIntegral_sub_le`: `|Si R - Si x| ≤ 2 / x` for `0 < x ≤ R`.
* `Real.abs_pi_div_two_sub_sineIntegral_le`: `|π / 2 - Si x| ≤ 2 / x` for `x > 0`.
* `Real.abs_sineIntegral_sub_pi_div_two_mul_sign_le`: `|Si u - (π / 2) sign u| ≤ 2 / |u|`.
* `Real.abs_integral_sin_mul_div_le`: `|∫_a^b sin (T v) / v dv| ≤ 2 Si π`.
* `Real.integral_abs_sin_mul_div_le`: `∫_{-T}^{T} |sin (ρ t) / t| dt ≤ 2 (1 + log (ρ T))` for
  `1 ≤ ρ T`.
* `TauCeti.integral_exp_mul_sin_mul_div_eq_sineIntegral`: exact evaluation of
  `∫_{-T}^{T} e^{i γ t} (sin (ρ t) / t) dt` as `Si ((ρ + γ) T) + Si ((ρ - γ) T)`.
* `TauCeti.norm_integral_exp_mul_sin_mul_div_pi_sub_ite_le`: indicator approximation
  `‖∫_{-T}^{T} e^{i γ t} (sin (ρ t) / (π t)) dt - 1_{|γ| < ρ}‖ ≤ 4 / (π T ||γ| - ρ|)`.

## References

* NIST Digital Library of Mathematical Functions, §6.2 (6.2.19), §6.12 (6.12.5 to 6.12.8) and
  §6.16 (the maxima of `Si`).
* G. Harman, *Prime-Detecting Sieves*, London Mathematical Society Monographs Series 33,
  Princeton University Press (2007), Chapter 3.
-/

public section

open Filter Set Topology intervalIntegral Real

namespace Real

/-- The **sine integral** `Si x = ∫_0^x sin t / t dt`. The integrand is written as the continuous
function `Real.sinc`, which agrees with `sin t / t` away from `t = 0`; see
`integral_sin_div_eq_sub` for the `sin t / t` spelling. -/
noncomputable def sineIntegral (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, sinc t

/-- The sine integral is a primitive of `sinc`. -/
theorem hasDerivAt_sineIntegral (x : ℝ) : HasDerivAt sineIntegral (sinc x) x :=
  (continuous_sinc.integral_hasStrictDerivAt 0 x).hasDerivAt

@[simp]
theorem deriv_sineIntegral : deriv sineIntegral = sinc :=
  funext fun x ↦ (hasDerivAt_sineIntegral x).deriv

theorem differentiable_sineIntegral : Differentiable ℝ sineIntegral :=
  fun x ↦ (hasDerivAt_sineIntegral x).differentiableAt

@[continuity, fun_prop]
theorem continuous_sineIntegral : Continuous sineIntegral :=
  differentiable_sineIntegral.continuous

@[simp]
theorem sineIntegral_zero : sineIntegral 0 = 0 := by
  simp [sineIntegral]

@[simp]
theorem sineIntegral_neg (x : ℝ) : sineIntegral (-x) = -sineIntegral x := by
  have H := integral_comp_neg (f := sinc) (a := 0) (b := x)
  simp only [sinc_neg, neg_zero] at H
  rw [sineIntegral, sineIntegral, integral_symm, ← H]

theorem odd_sineIntegral : Function.Odd sineIntegral :=
  sineIntegral_neg

/-- The integral of `sinc` over any oriented interval is a difference of sine integrals. -/
theorem integral_sinc_eq_sub (a b : ℝ) :
    ∫ t in a..b, sinc t = sineIntegral b - sineIntegral a :=
  (integral_interval_sub_left (continuous_sinc.intervalIntegrable 0 b)
    (continuous_sinc.intervalIntegrable 0 a)).symm

/-- The integral of `sin t / t` over any oriented interval is a difference of sine integrals. -/
theorem integral_sin_div_eq_sub (a b : ℝ) :
    ∫ t in a..b, sin t / t = sineIntegral b - sineIntegral a := by
  rw [← integral_sinc_eq_sub]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton (0 : ℝ))]
    with t ht _
  exact (sinc_of_ne_zero (by simpa using ht)).symm

theorem sineIntegral_eq_integral_sin_div (x : ℝ) :
    sineIntegral x = ∫ t in (0 : ℝ)..x, sin t / t := by
  simp [integral_sin_div_eq_sub]

/-- `Si x → -π / 2` as `x → -∞`, by oddness from the Dirichlet integral
`TauCeti.Contour.tendsto_integral_sinc_atTop`, which states `Si x → π / 2` as `x → ∞`. -/
theorem tendsto_sineIntegral_atBot : Tendsto sineIntegral atBot (𝓝 (-(π / 2))) := by
  have h : Tendsto sineIntegral atTop (𝓝 (π / 2)) := TauCeti.Contour.tendsto_integral_sinc_atTop
  simpa [Function.comp_def] using (h.comp tendsto_neg_atBot_atTop).neg

/-- As `T → ∞`, the sine integral of `T * u` tends to `π / 2` times the sign of `u`. -/
theorem tendsto_sineIntegral_mul_atTop (u : ℝ) :
    Tendsto (fun T ↦ sineIntegral (T * u)) atTop (𝓝 (π / 2 * sign u)) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [sign_of_neg hu, mul_neg_one]
    exact tendsto_sineIntegral_atBot.comp (tendsto_id.atTop_mul_const_of_neg hu)
  · simp
  · rw [sign_of_pos hu, mul_one]
    exact TauCeti.Contour.tendsto_integral_sinc_atTop.comp (tendsto_id.atTop_mul_const hu)

/-- The integrals over `[-R, R]` of a translated and dilated sinc function converge to `π / |a|` as
`R → ∞`, where `a ≠ 0` is the dilation factor. -/
theorem tendsto_integral_sinc_mul_sub {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, sinc (a * (x - t))) atTop (𝓝 (π / |a|)) := by
  have ha₀ : 0 < |a| := abs_pos.2 ha
  have habs (t : ℝ) : sinc (a * t) = sinc (|a| * t) := by
    rcases abs_choice a with h | h <;> simp [h]
  have hint (R : ℝ) : ∫ t in (-R)..R, sinc (a * (x - t)) =
      |a|⁻¹ * (sineIntegral (|a| * (x + R)) - sineIntegral (|a| * (x - R))) := by
    simp only [habs]
    rw [intervalIntegral.integral_comp_sub_left (fun s ↦ sinc (|a| * s)),
      intervalIntegral.integral_comp_mul_left sinc ha₀.ne', integral_sinc_eq_sub, sub_neg_eq_add,
      smul_eq_mul]
  have htop : Tendsto (fun R : ℝ ↦ |a| * (x + R)) atTop atTop :=
    (tendsto_atTop_add_const_left _ x tendsto_id).const_mul_atTop ha₀
  have hbot : Tendsto (fun R : ℝ ↦ |a| * (x - R)) atTop atBot :=
    (tendsto_atBot_add_const_left _ x tendsto_neg_atTop_atBot).const_mul_atBot ha₀
  have hSi : Tendsto sineIntegral atTop (𝓝 (π / 2)) := TauCeti.Contour.tendsto_integral_sinc_atTop
  have h := ((hSi.comp htop).sub (tendsto_sineIntegral_atBot.comp hbot)).const_mul (|a|⁻¹)
  have hval : |a|⁻¹ * (π / 2 - -(π / 2)) = π / |a| := by ring
  simp only [hint]
  rwa [hval] at h

/-! ### The comparison functions on `(0, ∞)` -/

/-- For `x ≠ 0`, the derivative of `Si x + (cos x + c) / x` is `-(cos x + c) / x²`. -/
private theorem hasDerivAt_sineIntegral_add_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ sineIntegral y + (cos y + c) / y) (-(cos x + c) / x ^ 2) x := by
  convert (hasDerivAt_sineIntegral x).add
    (((hasDerivAt_cos x).add_const c).div (hasDerivAt_id' x) hx) using 1
  rw [sinc_of_ne_zero hx]
  field_simp
  ring

private theorem continuousOn_sineIntegral_add_div (c : ℝ) :
    ContinuousOn (fun y ↦ sineIntegral y + (cos y + c) / y) (Ioi 0) := fun _ hy ↦
  (hasDerivAt_sineIntegral_add_div c (ne_of_gt hy)).continuousAt.continuousWithinAt

/-- `Si x + (cos x - 1) / x` is monotone on `(0, ∞)`. -/
private theorem monotoneOn_sineIntegral_add_cos_sub_one_div :
    MonotoneOn (fun y ↦ sineIntegral y + (cos y + -1) / y) (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ -(cos x + -1) / x ^ 2) (convex_Ioi 0)
    (continuousOn_sineIntegral_add_div (-1)) (fun x hx ↦ ?_) fun x _ ↦ ?_
  · rw [interior_Ioi] at hx
    exact (hasDerivAt_sineIntegral_add_div (-1) (ne_of_gt hx)).hasDerivWithinAt
  · exact div_nonneg (by linarith [cos_le_one x]) (sq_nonneg x)

/-- `Si x + (cos x + 1) / x` is antitone on `(0, ∞)`. -/
private theorem antitoneOn_sineIntegral_add_cos_add_one_div :
    AntitoneOn (fun y ↦ sineIntegral y + (cos y + 1) / y) (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ -(cos x + 1) / x ^ 2) (convex_Ioi 0)
    (continuousOn_sineIntegral_add_div 1) (fun x hx ↦ ?_) fun x _ ↦ ?_
  · rw [interior_Ioi] at hx
    exact (hasDerivAt_sineIntegral_add_div 1 (ne_of_gt hx)).hasDerivWithinAt
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [neg_one_le_cos x]) (sq_nonneg x)

private theorem tendsto_sineIntegral_add_div (c : ℝ) :
    Tendsto (fun y ↦ sineIntegral y + (cos y + c) / y) atTop (𝓝 (π / 2)) := by
  have hzero : Tendsto (fun y ↦ (cos y + c) / y) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -1 + c) (B := 1 + c)
      (.of_forall fun y ↦ by linarith [neg_one_le_cos y])
      (.of_forall fun y ↦ by linarith [cos_le_one y]) tendsto_id
  have hSi : Tendsto sineIntegral atTop (𝓝 (π / 2)) := TauCeti.Contour.tendsto_integral_sinc_atTop
  simpa using hSi.add hzero

/-! ### The tail bounds -/

/-- Between two positive points `x ≤ R` the sine integral moves by at most `2 / x`. -/
theorem abs_sineIntegral_sub_le {x R : ℝ} (hx : 0 < x) (hxR : x ≤ R) :
    |sineIntegral R - sineIntegral x| ≤ 2 / x := by
  have hR : 0 < R := hx.trans_le hxR
  have h₁ := monotoneOn_sineIntegral_add_cos_sub_one_div hx hR hxR
  have h₂ := antitoneOn_sineIntegral_add_cos_add_one_div hx hR hxR
  simp only at h₁ h₂
  have hx₁ : -2 / x ≤ (cos x + -1) / x := by
    gcongr
    linarith [neg_one_le_cos x]
  have hx₂ : (cos x + 1) / x ≤ 2 / x := by
    gcongr
    linarith [cos_le_one x]
  have hR₁ : (cos R + -1) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by linarith [cos_le_one R]) hR.le
  have hR₂ : 0 ≤ (cos R + 1) / R := div_nonneg (by linarith [neg_one_le_cos R]) hR.le
  rw [abs_le, neg_div']
  constructor <;> linarith

/-- The lower half of the sharp tail bound: `(cos x - 1) / x ≤ π / 2 - Si x` for `x > 0`. -/
theorem cos_sub_one_div_le_pi_div_two_sub_sineIntegral {x : ℝ} (hx : 0 < x) :
    (cos x - 1) / x ≤ π / 2 - sineIntegral x := by
  have h := ge_of_tendsto (tendsto_sineIntegral_add_div (-1)) <|
    (eventually_ge_atTop x).mono fun R hR ↦
      monotoneOn_sineIntegral_add_cos_sub_one_div hx (hx.trans_le hR) hR
  simp only [← sub_eq_add_neg] at h
  linarith

/-- The upper half of the sharp tail bound: `π / 2 - Si x ≤ (1 + cos x) / x` for `x > 0`. -/
theorem pi_div_two_sub_sineIntegral_le_one_add_cos_div {x : ℝ} (hx : 0 < x) :
    π / 2 - sineIntegral x ≤ (1 + cos x) / x := by
  have h := le_of_tendsto (tendsto_sineIntegral_add_div 1) <|
    (eventually_ge_atTop x).mono fun R hR ↦
      antitoneOn_sineIntegral_add_cos_add_one_div hx (hx.trans_le hR) hR
  simp only at h
  rw [add_comm (cos x) 1] at h
  linarith

/-- **Tail bound for the sine integral**: `|π / 2 - Si x| ≤ 2 / x` for `x > 0`. -/
theorem abs_pi_div_two_sub_sineIntegral_le {x : ℝ} (hx : 0 < x) :
    |π / 2 - sineIntegral x| ≤ 2 / x := by
  have h₁ := cos_sub_one_div_le_pi_div_two_sub_sineIntegral hx
  have h₂ := pi_div_two_sub_sineIntegral_le_one_add_cos_div hx
  have hx₁ : -2 / x ≤ (cos x - 1) / x := by
    gcongr
    linarith [neg_one_le_cos x]
  have hx₂ : (1 + cos x) / x ≤ 2 / x := by
    gcongr
    linarith [cos_le_one x]
  rw [abs_le, neg_div']
  constructor <;> linarith

/-- **Two-sided tail bound for the sine integral**: `|Si u - (π / 2) sign u| ≤ 2 / |u|` for every
real `u` (at `u = 0`, both sides vanish). -/
theorem abs_sineIntegral_sub_pi_div_two_mul_sign_le (u : ℝ) :
    |sineIntegral u - π / 2 * sign u| ≤ 2 / |u| := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [sign_of_neg hu, abs_of_neg hu]
    have h := abs_pi_div_two_sub_sineIntegral_le (neg_pos.2 hu)
    rw [sineIntegral_neg, sub_neg_eq_add, add_comm] at h
    simpa [mul_neg_one, sub_neg_eq_add] using h
  · simp
  · rw [sign_of_pos hu, mul_one, abs_of_pos hu, abs_sub_comm]
    exact abs_pi_div_two_sub_sineIntegral_le hu

/-! ### The global maximum -/

theorem sineIntegral_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sineIntegral x := by
  rcases le_or_gt x π with hxπ | hπx
  · exact integral_nonneg hx fun t ht ↦
      sinc_nonneg (abs_le.2 ⟨by linarith [pi_pos, ht.1], ht.2.trans hxπ⟩)
  have hx₀ : 0 < x := pi_pos.trans hπx
  have h := pi_div_two_sub_sineIntegral_le_one_add_cos_div hx₀
  have h₁ : (1 + cos x) / x ≤ 2 / x := by
    gcongr
    linarith [cos_le_one x]
  have h₂ : 2 / x ≤ 2 / π := by gcongr
  have h₃ : 2 / π ≤ π / 2 := by
    rw [div_le_div_iff₀ pi_pos two_pos]
    nlinarith [two_le_pi]
  linarith

theorem sineIntegral_pi_nonneg : 0 ≤ sineIntegral π :=
  sineIntegral_nonneg pi_pos.le

/-- The first maximum `Si π` of the sine integral is its global maximum. -/
theorem sineIntegral_le_sineIntegral_pi (x : ℝ) : sineIntegral x ≤ sineIntegral π := by
  rcases lt_or_ge x 0 with hx | hx
  · have := sineIntegral_nonneg (neg_nonneg.2 hx.le)
    rw [sineIntegral_neg] at this
    linarith [sineIntegral_pi_nonneg]
  rcases le_or_gt x π with hxπ | hπx
  · rw [← sub_nonneg, ← integral_sinc_eq_sub]
    exact integral_nonneg hxπ fun t ht ↦
      sinc_nonneg (abs_le.2 ⟨by linarith [pi_pos, ht.1], ht.2⟩)
  have hx₀ : 0 < x := pi_pos.trans hπx
  have h := antitoneOn_sineIntegral_add_cos_add_one_div pi_pos hx₀ hπx.le
  have hx₁ : 0 ≤ (cos x + 1) / x := div_nonneg (by linarith [neg_one_le_cos x]) hx₀.le
  simp only [cos_pi, neg_add_cancel, zero_div, add_zero] at h
  linarith

/-- **The sine integral is bounded by its first maximum**: `|Si x| ≤ Si π` for every real `x`. -/
theorem abs_sineIntegral_le (x : ℝ) : |sineIntegral x| ≤ sineIntegral π := by
  refine abs_le.2 ⟨?_, sineIntegral_le_sineIntegral_pi x⟩
  have := sineIntegral_le_sineIntegral_pi (-x)
  rw [sineIntegral_neg] at this
  linarith

/-- The first maximum of the sine integral is at most `π`. -/
theorem sineIntegral_pi_le_pi : sineIntegral π ≤ π := by
  have heq : sineIntegral π = ∫ t in (0 : ℝ)..π, sinc t := by
    simpa using (integral_sinc_eq_sub 0 π).symm
  rw [heq]
  simpa using integral_mono_on (μ := MeasureTheory.volume) pi_pos.le
    (continuous_sinc.intervalIntegrable 0 π)
    (continuous_const.intervalIntegrable 0 π) (fun t _ ↦ sinc_le_one t)

/-- At nonnegative arguments the sine integral varies by at most its first maximum. -/
theorem abs_sineIntegral_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |sineIntegral a - sineIntegral b| ≤ sineIntegral π := by
  have h₁ := sineIntegral_nonneg ha
  have h₂ := sineIntegral_nonneg hb
  have h₃ := sineIntegral_le_sineIntegral_pi a
  have h₄ := sineIntegral_le_sineIntegral_pi b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The truncated Dirichlet integral -/

/-- The truncated Dirichlet integral at frequency `T` is a difference of sine integrals. -/
theorem integral_sin_mul_div_eq_sub (T a b : ℝ) :
    ∫ v in a..b, sin (T * v) / v = sineIntegral (T * b) - sineIntegral (T * a) := by
  have h (v : ℝ) : sin (T * v) / v = T * (sin (T * v) / (T * v)) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    rcases eq_or_ne T 0 with rfl | hT
    · simp
    field_simp
  have hsub := smul_integral_comp_mul_left (f := fun u ↦ sin u / u) (a := a) (b := b) T
  simp only [smul_eq_mul] at hsub
  simp_rw [h]
  rw [integral_const_mul, hsub, integral_sin_div_eq_sub]

/-- **Uniform bound for the truncated Dirichlet integral**: for all real `a`, `b` and `T`,
`|∫_a^b sin (T v) / v dv| ≤ 2 Si π`. -/
theorem abs_integral_sin_mul_div_le (T a b : ℝ) :
    |∫ v in a..b, sin (T * v) / v| ≤ 2 * sineIntegral π := by
  rw [integral_sin_mul_div_eq_sub]
  have h₁ := abs_le.1 (abs_sineIntegral_le (T * b))
  have h₂ := abs_le.1 (abs_sineIntegral_le (T * a))
  exact abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

private theorem integral_abs_sin_mul_div_zero_inv_le (ρ : ℝ) :
    ∫ t in (0 : ℝ)..ρ⁻¹, |sin (ρ * t) / t| ≤ 1 := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [intervalIntegral.integral_symm]
    exact (neg_nonpos.2 (intervalIntegral.integral_nonneg (inv_nonpos.2 hρ) fun _ _ ↦
      abs_nonneg _)).trans zero_le_one
  have hmono := intervalIntegral.integral_mono_on (inv_pos.2 hρ).le
    (intervalIntegrable_sin_mul_div ρ 0 ρ⁻¹).abs (intervalIntegrable_const (c := ρ)) fun t _ ↦ by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [hρ.le]
      · rw [abs_div, div_le_iff₀ (abs_pos.2 ht0)]
        simpa [abs_mul, abs_of_pos hρ] using abs_sin_le_abs (x := ρ * t)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, inv_mul_cancel₀ hρ.ne'] at hmono
  exact hmono

private theorem integral_abs_sin_mul_div_inv_le {ρ T : ℝ} (hρ : 0 < ρ) (hinv_le : ρ⁻¹ ≤ T) :
    ∫ t in ρ⁻¹..T, |sin (ρ * t) / t| ≤ log (ρ * T) := by
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hT : 0 < T := hinv_pos.trans_le hinv_le
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume ρ⁻¹ T :=
    intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
      rw [uIcc_of_le hinv_le] at ht
      exact (hinv_pos.trans_le ht.1).ne') continuousOn_id
  have hmono := intervalIntegral.integral_mono_on hinv_le
    (intervalIntegrable_sin_mul_div ρ ρ⁻¹ T).abs hint_inv fun t ht ↦ by
      have htpos : 0 < t := hinv_pos.trans_le ht.1
      rw [abs_div, abs_of_pos htpos, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 htpos.le) (abs_sin_le_one _)
  rw [integral_inv_of_pos hinv_pos hT, div_inv_eq_mul, mul_comm T ρ] at hmono
  exact hmono

/-- **`L¹` bound for the truncated Dirichlet kernel**: whenever `1 ≤ ρ * T`,
`∫_{-T}^{T} |sin (ρ t) / t| dt ≤ 2 * (1 + log (ρ * T))`. -/
theorem integral_abs_sin_mul_div_le {ρ T : ℝ} (hρT : 1 ≤ ρ * T) :
    ∫ t in (-T)..T, |sin (ρ * t) / t| ≤ 2 * (1 + log (ρ * T)) := by
  have hlog_nonneg : 0 ≤ log (ρ * T) := log_nonneg hρT
  rcases lt_or_ge T 0 with hTneg | hTnonneg
  · have hnonpos : ∫ t in (-T)..T, |sin (ρ * t) / t| ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      exact neg_nonpos.2 (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
    exact hnonpos.trans (by positivity)
  have hT : 0 < T := lt_of_le_of_ne hTnonneg (fun h ↦ by rw [← h, mul_zero] at hρT; linarith)
  have hρ : 0 < ρ := pos_of_mul_pos_left (zero_lt_one.trans_le hρT) hT.le
  have hinv_le : ρ⁻¹ ≤ T := (inv_le_iff_one_le_mul₀' hρ).2 hρT
  have heven : ∫ t in (-T)..T, |sin (ρ * t) / t| = 2 * ∫ t in (0 : ℝ)..T, |sin (ρ * t) / t| := by
    have h := intervalIntegral.integral_eq_two_smul_of_even
      (g := fun t ↦ |sin (ρ * t) / t|)
      (.of_forall fun t ↦ by rw [mul_neg, sin_neg, neg_div_neg_eq]) T
    rwa [smul_eq_mul] at h
  rw [heven, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_mul_div ρ 0 ρ⁻¹).abs (intervalIntegrable_sin_mul_div ρ ρ⁻¹ T).abs]
  linarith [integral_abs_sin_mul_div_zero_inv_le ρ, integral_abs_sin_mul_div_inv_le hρ hinv_le]

end Real

/-! ### The truncated sine kernel -/

namespace TauCeti

open MeasureTheory

private theorem intervalIntegrable_mul_sin_mul_div {φ : ℝ → ℝ} (hφ : Continuous φ) (ρ a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ((φ t * (Real.sin (ρ * t) / t) : ℝ) : ℂ)) volume a b := by
  have h : IntervalIntegrable (fun t : ℝ ↦ φ t * (Real.sin (ρ * t) / t)) volume a b :=
    (Real.intervalIntegrable_sin_mul_div ρ a b).continuousOn_mul hφ.continuousOn
  exact ⟨Complex.ofRealCLM.integrable_comp h.left, Complex.ofRealCLM.integrable_comp h.right⟩

/-- Exact evaluation of the truncated Fourier–sine integral in terms of `Real.sineIntegral`:
`∫_{-T}^{T} e^{i γ t} (sin (ρ t) / t) dt = Si ((ρ + γ) T) + Si ((ρ - γ) T)`. -/
theorem integral_exp_mul_sin_mul_div_eq_sineIntegral (γ ρ T : ℝ) :
    ∫ t in (-T)..T,
        Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) * ((Real.sin (ρ * t) / t : ℝ) : ℂ) =
      ((Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T) : ℝ) : ℂ) := by
  have hsplit (t : ℝ) :
      Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) * ((Real.sin (ρ * t) / t : ℝ) : ℂ) =
        ((Real.cos (γ * t) * (Real.sin (ρ * t) / t) : ℝ) : ℂ) +
          ((Real.sin (γ * t) * (Real.sin (ρ * t) / t) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  have hintRe := intervalIntegrable_mul_sin_mul_div
    (by fun_prop : Continuous fun t ↦ Real.cos (γ * t)) ρ (-T) T
  have hintIm := (intervalIntegrable_mul_sin_mul_div
    (by fun_prop : Continuous fun t ↦ Real.sin (γ * t)) ρ (-T) T).mul_const Complex.I
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add hintRe hintIm, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have him : ∫ t in (-T)..T, Real.sin (γ * t) * (Real.sin (ρ * t) / t) = 0 :=
    intervalIntegral.integral_eq_zero_of_odd (.of_forall fun t ↦ by
      simp only [mul_neg, Real.sin_neg]
      ring) T
  have hre_pt (t : ℝ) :
      Real.cos (γ * t) * (Real.sin (ρ * t) / t) =
        (2 : ℝ)⁻¹ * (Real.sin ((ρ + γ) * t) / t + Real.sin ((ρ - γ) * t) / t) := by
    have htrig := Real.two_mul_sin_mul_cos (ρ * t) (γ * t)
    rw [← add_mul, ← sub_mul] at htrig
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination 2⁻¹ * t⁻¹ * htrig
  have hre : ∫ t in (-T)..T, Real.cos (γ * t) * (Real.sin (ρ * t) / t) =
      Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T) := by
    simp_rw [hre_pt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Real.intervalIntegrable_sin_mul_div (ρ + γ) (-T) T)
        (Real.intervalIntegrable_sin_mul_div (ρ - γ) (-T) T),
      Real.integral_sin_mul_div_eq_sub, Real.integral_sin_mul_div_eq_sub]
    simp only [mul_neg, Real.sineIntegral_neg, sub_neg_eq_add]
    ring
  rw [him, hre]
  simp

private theorem sign_add_sign_div_two_eq_ite {γ ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hγ : |γ| ≠ ρ) :
    (Real.sign ((ρ + γ) * T) + Real.sign ((ρ - γ) * T)) / 2 =
      if |γ| < ρ then (1 : ℝ) else 0 := by
  have hne₁ : γ ≠ -ρ := fun h ↦ hγ (by rw [h, abs_neg, abs_of_pos hρ])
  have hne₂ : γ ≠ ρ := fun h ↦ hγ (by rw [h, abs_of_pos hρ])
  rw [mul_comm (ρ + γ) T, mul_comm (ρ - γ) T, Real.sign_mul_of_pos hT, Real.sign_mul_of_pos hT,
    show ρ + γ = -(-ρ - γ) by ring, Real.sign_neg, add_comm, ← sub_eq_add_neg,
    Real.sign_sub_sub_sign_sub_div_two (a := -ρ) (b := ρ) (by linarith) γ]
  simp [Set.indicator_apply, Set.mem_Ioo, abs_lt, hne₁, hne₂]

private theorem integral_exp_mul_sin_mul_div_pi (γ ρ T : ℝ) :
    ∫ t in (-T)..T,
        Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) *
          ((Real.sin (ρ * t) / (Real.pi * t) : ℝ) : ℂ) =
      (((Real.sineIntegral ((ρ + γ) * T) +
          Real.sineIntegral ((ρ - γ) * T)) / Real.pi : ℝ) : ℂ) := by
  have hpt (t : ℝ) :
      Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) * ((Real.sin (ρ * t) / (Real.pi * t) : ℝ) : ℂ) =
        (Real.pi : ℂ)⁻¹ *
          (Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) * ((Real.sin (ρ * t) / t : ℝ) : ℂ)) := by
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_sin_mul_div_eq_sineIntegral]
  push_cast
  ring

/-- **Sine-kernel indicator approximation**: for `0 ≤ ρ`, `0 < T`, and `|γ| ≠ ρ`, the truncated
sine-kernel integral approximates `1_{|γ| < ρ}` with error at most `4 / (π T ||γ| - ρ|)`. -/
theorem norm_integral_exp_mul_sin_mul_div_pi_sub_ite_le {γ ρ T : ℝ}
    (hρ : 0 ≤ ρ) (hT : 0 < T) (hγ : |γ| ≠ ρ) :
    ‖(∫ t in (-T)..T,
        Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) *
          ((Real.sin (ρ * t) / (Real.pi * t) : ℝ) : ℂ)) -
      (if |γ| < ρ then (1 : ℂ) else 0)‖ ≤ 4 / (Real.pi * T * |(|γ| - ρ)|) := by
  rw [integral_exp_mul_sin_mul_div_pi]
  have hcast :
      (((Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T)) / Real.pi : ℝ) : ℂ) -
        (if |γ| < ρ then (1 : ℂ) else 0) =
      (((Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T)) / Real.pi -
        (if |γ| < ρ then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    split_ifs <;> push_cast <;> rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rcases hρ.eq_or_lt with rfl | hρpos
  · simp only [zero_add, zero_sub, neg_mul, Real.sineIntegral_neg, add_neg_cancel, zero_div,
      not_lt.2 (abs_nonneg γ), ↓reduceIte, sub_zero, abs_zero]
    positivity
  have hdiff :
      (Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T)) / Real.pi -
        (if |γ| < ρ then (1 : ℝ) else 0) =
      ((Real.sineIntegral ((ρ + γ) * T) - Real.pi / 2 * Real.sign ((ρ + γ) * T)) +
        (Real.sineIntegral ((ρ - γ) * T) - Real.pi / 2 * Real.sign ((ρ - γ) * T))) / Real.pi := by
    rw [← sign_add_sign_div_two_eq_ite hρpos hT hγ]
    field_simp [Real.pi_ne_zero]
    ring
  have hgap : 0 < |(|γ| - ρ)| := abs_pos.2 (sub_ne_zero.2 hγ)
  have hle₁ : |(|γ| - ρ)| ≤ |ρ + γ| := by
    have h := abs_abs_sub_abs_le_abs_sub (-γ) ρ
    rwa [abs_neg, abs_of_pos hρpos, show -γ - ρ = -(ρ + γ) by ring, abs_neg] at h
  have hle₂ : |(|γ| - ρ)| ≤ |ρ - γ| := by
    simpa [abs_of_pos hρpos, abs_sub_comm] using abs_abs_sub_abs_le_abs_sub γ ρ
  have h₁ := Real.abs_sineIntegral_sub_pi_div_two_mul_sign_le ((ρ + γ) * T)
  have h₂ := Real.abs_sineIntegral_sub_pi_div_two_mul_sign_le ((ρ - γ) * T)
  rw [abs_mul, abs_of_pos hT] at h₁ h₂
  rw [hdiff, abs_div, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (2 / (|(|γ| - ρ)| * T) + 2 / (|(|γ| - ρ)| * T)) / Real.pi := by
          gcongr
          refine (abs_add_le _ _).trans (add_le_add (h₁.trans ?_) (h₂.trans ?_)) <;>
            exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hgap hT)
              (mul_le_mul_of_nonneg_right (by assumption) hT.le)
    _ = 4 / (Real.pi * T * |(|γ| - ρ)|) := by
          field_simp [Real.pi_ne_zero]
          ring

end TauCeti
