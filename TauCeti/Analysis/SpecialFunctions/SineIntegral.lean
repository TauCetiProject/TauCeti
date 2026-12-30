/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Bounds for the sine integral

This file defines the sine integral `Si x = ∫_0^x sin t / t dt` and proves the explicit bounds
used to truncate Dirichlet-kernel integrals:

* `Si` is odd and continuous, with derivative `sinc`, and tends to `-π / 2` at `-∞`;
* `|Si x| ≤ Si π` for every real `x`, the first maximum of `Si` being its global maximum, and
  `π / 2 < Si π`;
* `(cos x - 1) / x ≤ π / 2 - Si x ≤ (1 + cos x) / x` for `x > 0`, so `|π / 2 - Si x| ≤ 2 / x`;
* `|∫_a^b sin (T v) / v dv| ≤ 2 Si π` for all real `a`, `b` and `T`.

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
* `Real.isLeast_isLocalMax_sineIntegral`: the first positive local maximum of `Si` is at `π`.
* `Real.pi_div_two_lt_sineIntegral_pi`: `π / 2 < Si π`.
* `Real.abs_sineIntegral_sub_le`: `|Si R - Si x| ≤ 2 / x` for `0 < x ≤ R`.
* `Real.abs_pi_div_two_sub_sineIntegral_le`: `|π / 2 - Si x| ≤ 2 / x` for `x > 0`.
* `Real.sin_mul_div_eq_mul_sinc`: the Dirichlet kernel `sin (T v) / v` is `T sinc (T v)` for
  `v ≠ 0`.
* `IntervalIntegrable.sin_mul_div_smul`: the Dirichlet kernel times an interval integrable function
  is interval integrable.
* `Real.abs_integral_sin_mul_div_le`: `|∫_a^b sin (T v) / v dv| ≤ 2 Si π`.

## References

* NIST Digital Library of Mathematical Functions, §6.2 (6.2.19), §6.12 (6.12.5 to 6.12.8) and
  §6.16 (the maxima of `Si`).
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

/-- The first maximum of the sine integral exceeds its limit `π / 2` at infinity. -/
theorem pi_div_two_lt_sineIntegral_pi : π / 2 < sineIntegral π := by
  have hanti : StrictAntiOn (fun y ↦ sineIntegral y + (cos y + 1) / y) (Icc π (2 * π)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x ↦ -(cos x + 1) / x ^ 2)
      (convex_Icc _ _)
      ((continuousOn_sineIntegral_add_div 1).mono fun x hx ↦ pi_pos.trans_le hx.1)
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    all_goals rw [interior_Icc] at hx
    · exact (hasDerivAt_sineIntegral_add_div 1 (pi_pos.trans hx.1).ne').hasDerivWithinAt
    · have hcos : -1 < cos x := by
        rw [← cos_pi, ← cos_two_pi_sub x]
        exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.2]) le_rfl (by linarith [hx.1])
      exact div_neg_of_neg_of_pos (by linarith) (pow_pos (pi_pos.trans hx.1) 2)
  have h := hanti (left_mem_Icc.2 (by linarith [pi_pos])) (right_mem_Icc.2 (by linarith [pi_pos]))
    (by linarith [pi_pos])
  have h₂ := pi_div_two_sub_sineIntegral_le_one_add_cos_div two_pi_pos
  simp only [cos_pi, neg_add_cancel, zero_div, add_zero] at h
  rw [add_comm (1 : ℝ)] at h₂
  linarith

/-- **The first positive maximum of the sine integral is at `π`** (DLMF §6.16(i)): `π` is the least
positive real at which `Si` has a local maximum. -/
theorem isLeast_isLocalMax_sineIntegral : IsLeast {x | 0 < x ∧ IsLocalMax sineIntegral x} π := by
  refine ⟨⟨pi_pos, .of_forall sineIntegral_le_sineIntegral_pi⟩, fun x ⟨hx, hmax⟩ ↦ ?_⟩
  by_contra! hxπ
  have h := hmax.hasDerivAt_eq_zero (hasDerivAt_sineIntegral x)
  exact (sinc_pos (abs_lt.2 ⟨by linarith, hxπ⟩)).ne' h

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

/-- Away from `0`, the Dirichlet kernel `sin (T v) / v` agrees with the continuous function
`T sinc (T v)`. -/
theorem sin_mul_div_eq_mul_sinc (T : ℝ) {v : ℝ} (hv : v ≠ 0) :
    sin (T * v) / v = T * sinc (T * v) := by
  rw [div_eq_iff hv, ← mul_sinc (T * v)]
  ring

/-- The product of the Dirichlet kernel `sin (T v) / v` with an interval integrable function is
interval integrable. -/
theorem _root_.IntervalIntegrable.sin_mul_div_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a b : ℝ} (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (T : ℝ) : IntervalIntegrable (fun v ↦ (sin (T * v) / v) • g v) MeasureTheory.volume a b := by
  refine (hg.continuousOn_smul (f := fun v ↦ T * sinc (T * v))
    (by fun_prop : Continuous fun v ↦ T * sinc (T * v)).continuousOn).congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_of_ae
    (MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ)))] with v hv
  rw [sin_mul_div_eq_mul_sinc T hv]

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

end Real
