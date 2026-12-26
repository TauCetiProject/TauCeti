/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.NumberTheory.Harmonic.FloorSum

/-!
# Removal of cross-conditions in bilinear sums and Type II range reflection

This file establishes the analytic sine-kernel approximation used in Harman's sieve to remove
cross-conditions `f m ≤ g n` from bilinear sums, together with Type II range reflection.

## Main results

* `TauCeti.integral_exp_mul_sin_div_eq_sineIntegral`: exact evaluation of the truncated sine-kernel
  integral `∫_{-T}^{T} e^{i γ t} sin (ρ t) / (π t) dt` in terms of `Real.sineIntegral`.
* `TauCeti.abs_sineIntegral_sub_pi_div_two_mul_sign_le`: two-sided tail bound
  `|Si u - (π / 2) sign u| ≤ 2 / |u|` for every real `u`.
* `TauCeti.norm_integral_exp_mul_sin_div_sub_indicator_le`: approximation of the indicator
  `1_{|γ| < ρ}` by the truncated sine kernel, with error `4 / (π T ||γ| - ρ|)`.
* `TauCeti.integral_abs_sin_div_le`: `L¹` bound
  `∫_{-T}^{T} |sin (ρ t)| / (π |t|) dt ≤ (2 / π) (1 + log (ρ T))` for `1 ≤ ρ T`.
* `TauCeti.PrimeDetectingSieve.typeI_of_typeII`: Type II information implies Type I information.
* `TauCeti.PrimeDetectingSieve.bilinear_crossCondition`: removal of a cross-condition `f m ≤ g n`
  from a bilinear sum over `𝓜`, losing `3 log (2 x)` in the Type II bound and `5 W` in the
  supremum weight bound.
* `TauCeti.PrimeDetectingSieve.typeII_reflection_of_subset` and
  `TauCeti.PrimeDetectingSieve.typeII_reflection`: reflection of Type II information from
  `(U, V]` to `[x / V, x / (2 U)]` for weights supported in `(x / 2, x]`.

## References

* G. Harman, *Prime-Detecting Sieves*, London Mathematical Society Monographs Series 33,
  Princeton University Press (2007), Chapter 3 (Theorem 3.1).
-/

public section

noncomputable section

open Finset MeasureTheory intervalIntegral

namespace TauCeti

/-! ### Sine-kernel integral identity and bounds -/

private theorem ae_sin_mul_div_eq_mul_sinc (c : ℝ) :
    ∀ᵐ t : ℝ, Real.sin (c * t) / t = c * Real.sinc (c * t) := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hc ht0)]
    field_simp

private theorem intervalIntegrable_sin_mul_div (c a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin (c * t) / t) volume a b := by
  have hcont : Continuous fun t : ℝ ↦ c * Real.sinc (c * t) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  exact (hcont.intervalIntegrable a b).congr_ae
    ((ae_restrict_of_ae (ae_sin_mul_div_eq_mul_sinc c)).mono fun _ h ↦ h.symm)

private theorem intervalIntegrable_mul_sin_div {φ : ℝ → ℝ} (hφ : Continuous φ) (ρ a b : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((φ t * (Real.sin (ρ * t) / (Real.pi * t)) : ℝ) : ℂ)) volume a b := by
  have hc : Continuous fun t : ℝ ↦
      ((φ t * (ρ / Real.pi * Real.sinc (ρ * t)) : ℝ) : ℂ) := by fun_prop
  refine (hc.intervalIntegrable a b).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_sin_mul_div_eq_mul_sinc ρ)] with t ht
  have h : Real.sin (ρ * t) / (Real.pi * t) = ρ / Real.pi * Real.sinc (ρ * t) := by
    rw [div_mul_eq_div_div_swap, ht]
    ring
  rw [h]

private theorem intervalIntegrable_abs_sin_mul_div (ρ a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |Real.sin (ρ * t)| / (Real.pi * |t|)) volume a b := by
  have hcont : Continuous fun t : ℝ ↦ (|ρ| / Real.pi) * |Real.sinc (ρ * t)| :=
    continuous_const.mul
      (continuous_abs.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))
  refine (hcont.intervalIntegrable a b).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)))] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hρ ht0), abs_div, abs_mul]
    have hρa : |ρ| ≠ 0 := abs_ne_zero.2 hρ
    field_simp

private theorem intervalIntegrable_exp_mul_sin_div (γ ρ a b : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦
        Complex.exp (Complex.I * ((γ : ℂ) * (t : ℂ))) * (Real.sin (ρ * t) / (Real.pi * t) : ℂ))
      volume a b := by
  have hcont : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * ((γ : ℂ) * (t : ℂ))) *
        ((ρ / Real.pi * Real.sinc (ρ * t) : ℝ) : ℂ) := by
    fun_prop
  refine (hcont.intervalIntegrable a b).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_sin_mul_div_eq_mul_sinc ρ)] with t ht
  congr 1
  have h : Real.sin (ρ * t) / (Real.pi * t) = ρ / Real.pi * Real.sinc (ρ * t) := by
    rw [div_mul_eq_div_div_swap, ht]
    ring
  rw [← h]
  push_cast
  rfl

/-- Exact evaluation of the truncated sine-kernel integral in terms of `Real.sineIntegral`:
`∫_{-T}^{T} e^{i γ t} sin (ρ t) / (π t) dt = (Si ((ρ + γ) T) + Si ((ρ - γ) T)) / π`. -/
theorem integral_exp_mul_sin_div_eq_sineIntegral (γ ρ T : ℝ) :
    ∫ t in (-T)..T,
        Complex.exp (Complex.I * ((γ : ℂ) * (t : ℂ))) * (Real.sin (ρ * t) / (Real.pi * t) : ℂ) =
      ((Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T)) / Real.pi : ℂ) := by
  have hsplit (t : ℝ) :
      Complex.exp (Complex.I * ((γ : ℂ) * (t : ℂ))) * (Real.sin (ρ * t) / (Real.pi * t) : ℂ) =
        ((Real.cos (γ * t) * (Real.sin (ρ * t) / (Real.pi * t)) : ℝ) : ℂ) +
          ((Real.sin (γ * t) * (Real.sin (ρ * t) / (Real.pi * t)) : ℝ) : ℂ) * Complex.I := by
    have hexp : Complex.exp (Complex.I * ((γ : ℂ) * (t : ℂ))) =
        (Real.cos (γ * t) : ℂ) + (Real.sin (γ * t) : ℂ) * Complex.I := by
      rw [← Complex.exp_ofReal_mul_I]
      congr 1; push_cast; ring
    rw [hexp]; push_cast; ring
  have hintRe := intervalIntegrable_mul_sin_div (by fun_prop : Continuous fun t ↦ Real.cos (γ * t))
    ρ (-T) T
  have hintIm := (intervalIntegrable_mul_sin_div
    (by fun_prop : Continuous fun t ↦ Real.sin (γ * t)) ρ (-T) T).mul_const Complex.I
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add hintRe hintIm, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have him : ∫ t in (-T)..T, Real.sin (γ * t) * (Real.sin (ρ * t) / (Real.pi * t)) = 0 :=
    intervalIntegral.integral_eq_zero_of_odd (.of_forall fun t ↦ by
      simp only [mul_neg, Real.sin_neg]; ring) T
  have hre_pt (t : ℝ) :
      Real.cos (γ * t) * (Real.sin (ρ * t) / (Real.pi * t)) =
        (2 * Real.pi)⁻¹ * (Real.sin ((ρ + γ) * t) / t + Real.sin ((ρ - γ) * t) / t) := by
    have htrig : Real.sin ((ρ + γ) * t) + Real.sin ((ρ - γ) * t) =
        2 * Real.sin (ρ * t) * Real.cos (γ * t) := by
      rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
    calc
      Real.cos (γ * t) * (Real.sin (ρ * t) / (Real.pi * t))
          = (2 * Real.sin (ρ * t) * Real.cos (γ * t)) / (2 * Real.pi * t) := by ring
      _ = (Real.sin ((ρ + γ) * t) + Real.sin ((ρ - γ) * t)) / (2 * Real.pi * t) := by rw [htrig]
      _ = (2 * Real.pi)⁻¹ * (Real.sin ((ρ + γ) * t) / t + Real.sin ((ρ - γ) * t) / t) := by ring
  have hre : ∫ t in (-T)..T, Real.cos (γ * t) * (Real.sin (ρ * t) / (Real.pi * t)) =
      (Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T)) / Real.pi := by
    simp_rw [hre_pt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_sin_mul_div (ρ + γ) (-T) T)
        (intervalIntegrable_sin_mul_div (ρ - γ) (-T) T),
      Real.integral_sin_mul_div_eq_sub, Real.integral_sin_mul_div_eq_sub]
    simp only [mul_neg, Real.sineIntegral_neg, sub_neg_eq_add]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rw [him, hre]; push_cast; ring

/-- Two-sided tail bound for the sine integral: `|Si u - (π / 2) sign u| ≤ 2 / |u|` for every
real `u` (at `u = 0`, both sides vanish). -/
theorem abs_sineIntegral_sub_pi_div_two_mul_sign_le (u : ℝ) :
    |Real.sineIntegral u - (Real.pi / 2) * Real.sign u| ≤ 2 / |u| := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu, abs_of_neg hu]
    have h := Real.abs_pi_div_two_sub_sineIntegral_le (neg_pos.2 hu)
    rw [Real.sineIntegral_neg, sub_neg_eq_add, add_comm] at h
    simpa [mul_neg_one, sub_neg_eq_add] using h
  · simp
  · rw [Real.sign_of_pos hu, mul_one, abs_of_pos hu, abs_sub_comm]
    exact Real.abs_pi_div_two_sub_sineIntegral_le hu

private theorem sign_add_sign_div_two_eq_indicator {γ ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hγ : |γ| ≠ ρ) :
    (Real.sign ((ρ + γ) * T) + Real.sign ((ρ - γ) * T)) / 2 =
      if |γ| < ρ then (1 : ℝ) else 0 := by
  rcases lt_or_gt_of_ne hγ with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have h1 : 0 < (ρ + γ) * T := mul_pos (by linarith [(abs_lt.1 hlt).1]) hT
    have h2 : 0 < (ρ - γ) * T := mul_pos (by linarith [(abs_lt.1 hlt).2]) hT
    rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
    norm_num
  · simp only [not_lt.2 hgt.le, ↓reduceIte]
    rcases lt_abs.1 hgt with hγρ | hγρ
    · have h1 : 0 < (ρ + γ) * T := mul_pos (by linarith) hT
      have h2 : (ρ - γ) * T < 0 := mul_neg_of_neg_of_pos (by linarith) hT
      rw [Real.sign_of_pos h1, Real.sign_of_neg h2]
      norm_num
    · have h1 : (ρ + γ) * T < 0 := mul_neg_of_neg_of_pos (by linarith) hT
      have h2 : 0 < (ρ - γ) * T := mul_pos (by linarith) hT
      rw [Real.sign_of_neg h1, Real.sign_of_pos h2]
      norm_num

/-- **Sine-kernel indicator approximation**: for `0 ≤ ρ`, `0 < T`, and `|γ| ≠ ρ`, the truncated
sine-kernel integral approximates `1_{|γ| < ρ}` with error at most `4 / (π T ||γ| - ρ|)`. -/
theorem norm_integral_exp_mul_sin_div_sub_indicator_le {γ ρ T : ℝ}
    (hρ : 0 ≤ ρ) (hT : 0 < T) (hγ : |γ| ≠ ρ) :
    ‖(∫ t in (-T)..T,
        Complex.exp (Complex.I * ((γ : ℂ) * (t : ℂ))) * (Real.sin (ρ * t) / (Real.pi * t) : ℂ)) -
      (if |γ| < ρ then (1 : ℂ) else 0)‖ ≤ 4 / (Real.pi * T * |(|γ| - ρ)|) := by
  rw [integral_exp_mul_sin_div_eq_sineIntegral]
  have hcast :
      ((Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T)) / Real.pi : ℂ) -
        (if |γ| < ρ then (1 : ℂ) else 0) =
      (((Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T)) / Real.pi -
        (if |γ| < ρ then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    split_ifs <;> push_cast <;> rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rcases hρ.eq_or_lt with rfl | hρpos
  · have hlt : ¬ |γ| < 0 := not_lt.2 (abs_nonneg γ)
    simp only [zero_add, zero_sub, neg_mul, Real.sineIntegral_neg, add_neg_cancel, zero_div,
      hlt, ↓reduceIte, sub_zero, abs_zero]
    positivity
  have hdiff :
      (Real.sineIntegral ((ρ + γ) * T) + Real.sineIntegral ((ρ - γ) * T)) / Real.pi -
        (if |γ| < ρ then (1 : ℝ) else 0) =
      ((Real.sineIntegral ((ρ + γ) * T) - Real.pi / 2 * Real.sign ((ρ + γ) * T)) +
        (Real.sineIntegral ((ρ - γ) * T) - Real.pi / 2 * Real.sign ((ρ - γ) * T))) / Real.pi := by
    rw [← sign_add_sign_div_two_eq_indicator hρpos hT hγ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hgap : 0 < |(|γ| - ρ)| := abs_pos.2 (sub_ne_zero.2 hγ)
  have hle1 : |(|γ| - ρ)| ≤ |ρ + γ| := by
    have h := abs_abs_sub_abs_le_abs_sub (-γ) ρ
    rw [abs_neg, abs_of_pos hρpos, show -γ - ρ = -(ρ + γ) by ring, abs_neg] at h
    exact h
  have hle2 : |(|γ| - ρ)| ≤ |ρ - γ| := by
    simpa [abs_of_pos hρpos, abs_sub_comm] using abs_abs_sub_abs_le_abs_sub γ ρ
  have h1 := abs_sineIntegral_sub_pi_div_two_mul_sign_le ((ρ + γ) * T)
  have h2 := abs_sineIntegral_sub_pi_div_two_mul_sign_le ((ρ - γ) * T)
  rw [abs_mul, abs_of_pos hT] at h1 h2
  have hb1 : 2 / (|ρ + γ| * T) ≤ 2 / (|(|γ| - ρ)| * T) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hgap hT)
      (mul_le_mul_of_nonneg_right hle1 hT.le)
  have hb2 : 2 / (|ρ - γ| * T) ≤ 2 / (|(|γ| - ρ)| * T) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hgap hT)
      (mul_le_mul_of_nonneg_right hle2 hT.le)
  rw [hdiff, abs_div, abs_of_pos Real.pi_pos]
  calc
    |(Real.sineIntegral ((ρ + γ) * T) - Real.pi / 2 * Real.sign ((ρ + γ) * T)) +
        (Real.sineIntegral ((ρ - γ) * T) - Real.pi / 2 * Real.sign ((ρ - γ) * T))| / Real.pi
        ≤ (2 / (|(|γ| - ρ)| * T) + 2 / (|(|γ| - ρ)| * T)) / Real.pi := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add (h1.trans hb1) (h2.trans hb2))
    _ = 4 / (Real.pi * T * |(|γ| - ρ)|) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

private theorem integral_abs_sin_div_zero_inv_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in (0 : ℝ)..ρ⁻¹, |Real.sin (ρ * t)| / (Real.pi * |t|) ≤ 1 / Real.pi := by
  have hmono := intervalIntegral.integral_mono_on (inv_pos.2 hρ).le
    (intervalIntegrable_abs_sin_mul_div ρ 0 ρ⁻¹) (intervalIntegrable_const (c := ρ / Real.pi))
    fun t _ ↦ by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [mul_zero, Real.sin_zero, abs_zero, div_zero]
        positivity
      · have hsin : |Real.sin (ρ * t)| ≤ |ρ * t| := by
          simpa using Real.abs_sin_sub_sin_le (ρ * t) 0
        rw [abs_mul, abs_of_pos hρ] at hsin
        rw [div_le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.2 ht0)) Real.pi_pos]
        nlinarith [Real.pi_pos]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact hmono.trans_eq (by field_simp [hρ.ne', Real.pi_ne_zero])

private theorem integral_abs_sin_div_inv_le {ρ T : ℝ} (hρ : 0 < ρ) (hinv_le : ρ⁻¹ ≤ T) :
    ∫ t in ρ⁻¹..T, |Real.sin (ρ * t)| / (Real.pi * |t|) ≤ Real.log (ρ * T) / Real.pi := by
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hT : 0 < T := hinv_pos.trans_le hinv_le
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (Real.pi : ℝ)⁻¹ * t⁻¹) volume ρ⁻¹ T :=
    (intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
      rw [Set.uIcc_of_le hinv_le] at ht; exact (hinv_pos.trans_le ht.1).ne')
      continuousOn_id).const_mul _
  have hmono := intervalIntegral.integral_mono_on hinv_le
    (intervalIntegrable_abs_sin_mul_div ρ ρ⁻¹ T) hint_inv fun t ht ↦ by
      have htpos : 0 < t := hinv_pos.trans_le ht.1
      rw [abs_of_pos htpos, div_eq_mul_inv, mul_inv]
      calc
        |Real.sin (ρ * t)| * (Real.pi⁻¹ * t⁻¹)
            ≤ 1 * (Real.pi⁻¹ * t⁻¹) := by gcongr; exact Real.abs_sin_le_one _
        _ = Real.pi⁻¹ * t⁻¹ := one_mul _
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hinv_pos hT, div_inv_eq_mul,
    mul_comm T ρ, ← div_eq_inv_mul] at hmono
  exact hmono

/-- **`L¹` bound for the truncated sine kernel**: whenever `1 ≤ ρ * T`,
`∫_{-T}^{T} |sin (ρ t)| / (π |t|) dt ≤ (2 / π) * (1 + log (ρ * T))`. -/
theorem integral_abs_sin_div_le {ρ T : ℝ} (hρT : 1 ≤ ρ * T) :
    ∫ t in (-T)..T, |Real.sin (ρ * t)| / (Real.pi * |t|) ≤
      (2 / Real.pi) * (1 + Real.log (ρ * T)) := by
  have hlog_nonneg : 0 ≤ Real.log (ρ * T) := Real.log_nonneg hρT
  rcases lt_or_ge T 0 with hTneg | hTnonneg
  · have hnonpos : ∫ t in (-T)..T, |Real.sin (ρ * t)| / (Real.pi * |t|) ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      exact neg_nonpos.2 (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ by positivity)
    exact hnonpos.trans (by positivity)
  have hT : 0 < T := lt_of_le_of_ne hTnonneg (fun h ↦ by rw [← h, mul_zero] at hρT; linarith)
  have hρ : 0 < ρ := pos_of_mul_pos_left (zero_lt_one.trans_le hρT) hT.le
  have hinv_le : ρ⁻¹ ≤ T := (inv_le_iff_one_le_mul₀' hρ).2 hρT
  have heven : ∫ t in (-T)..T, |Real.sin (ρ * t)| / (Real.pi * |t|) =
      2 * ∫ t in (0 : ℝ)..T, |Real.sin (ρ * t)| / (Real.pi * |t|) := by
    have h := intervalIntegral.integral_eq_two_smul_of_even
      (g := fun t ↦ |Real.sin (ρ * t)| / (Real.pi * |t|))
      (.of_forall fun t ↦ by rw [mul_neg, Real.sin_neg, abs_neg, abs_neg]) T
    rwa [smul_eq_mul] at h
  rw [heven, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_sin_mul_div ρ 0 ρ⁻¹) (intervalIntegrable_abs_sin_mul_div ρ ρ⁻¹ T)]
  have h1 := integral_abs_sin_div_zero_inv_le hρ
  have h2 := integral_abs_sin_div_inv_le hρ hinv_le
  calc
    2 * ((∫ t in (0 : ℝ)..ρ⁻¹, |Real.sin (ρ * t)| / (Real.pi * |t|)) +
        ∫ t in ρ⁻¹..T, |Real.sin (ρ * t)| / (Real.pi * |t|))
        ≤ 2 * (1 / Real.pi + Real.log (ρ * T) / Real.pi) := by linarith
    _ = (2 / Real.pi) * (1 + Real.log (ρ * T)) := by ring

end TauCeti

namespace TauCeti.PrimeDetectingSieve

open TauCeti

/-! ### Type I from Type II -/

/-- Type II information `Y` on `𝓜` implies Type I information `Y` on `𝓜` (take `b = 1`). -/
theorem typeI_of_typeII {R : Type*} [NormedRing R] [NormOneClass R]
    {x Y : ℝ} {w : ℕ → R} {𝓜 : Finset ℕ}
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y)
    {a : ℕ → R} (ha : ∀ m, ‖a m‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, a m * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w (m * n)‖ ≤ Y := by
  have h := hII a (fun _ ↦ 1) ha (fun _ ↦ by simp)
  simpa only [mul_one, Finset.mul_sum] using h

/-! ### Removal of cross-conditions -/

private theorem inv_le_abs_log_div_of_ne {A B : ℕ} {M : ℝ} (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hAM : (A : ℝ) ≤ M) (hBM : (B : ℝ) ≤ M) (hne : A ≠ B) :
    1 / M ≤ |Real.log ((A : ℝ) / B)| := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA1
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
  have hMpos : 0 < M := hApos.trans_le hAM
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgap : (A : ℝ) + 1 ≤ B := by exact_mod_cast (show A + 1 ≤ B by omega)
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hBpos hApos)
    rw [inv_div] at h1
    have h2 : 1 / M ≤ 1 - (A : ℝ) / B := by
      rw [one_sub_div hBpos.ne', div_le_div_iff₀ hMpos hBpos]
      nlinarith
    have h3 : Real.log ((B : ℝ) / A) ≤ |Real.log ((A : ℝ) / B)| := by
      have heq : Real.log ((B : ℝ) / A) = -Real.log ((A : ℝ) / B) := by
        rw [← Real.log_inv, inv_div]
      exact heq ▸ neg_le_abs _
    exact h2.trans (h1.trans h3)
  · have hgap : (B : ℝ) + 1 ≤ A := by exact_mod_cast (show B + 1 ≤ A by omega)
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hApos hBpos)
    rw [inv_div] at h1
    have h2 : 1 / M ≤ 1 - (B : ℝ) / A := by
      rw [one_sub_div hApos.ne', div_le_div_iff₀ hMpos hApos]
      nlinarith
    exact h2.trans (h1.trans (le_abs_self _))

private theorem crossCondition_freq_spec {x : ℝ} {u v : ℕ}
    (hu : 1 ≤ u ∧ (u : ℝ) ≤ 2 * x) (hv : 1 ≤ v ∧ (v : ℝ) ≤ 2 * x) :
    let ρ := Real.log (4 * x)
    let γ := Real.log (v : ℝ) - Real.log ((u : ℝ) - 1 / 2) - ρ
    (|γ| < ρ ↔ u ≤ v) ∧ 1 / (4 * x) ≤ |(|γ| - ρ)| := by
  intro ρ γ
  have hhalf : (0 : ℝ) < (u : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ u := mod_cast hu.1; linarith
  have hB1 : 1 ≤ 2 * u - 1 := by omega
  have hA1 : 1 ≤ 2 * v := by omega
  have hApos : (0 : ℝ) < ((2 * v : ℕ) : ℝ) := by exact_mod_cast hA1
  have hBpos : (0 : ℝ) < ((2 * u - 1 : ℕ) : ℝ) := by exact_mod_cast hB1
  have hBcast : ((2 * u - 1 : ℕ) : ℝ) = 2 * ((u : ℝ) - 1 / 2) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * u)]; push_cast; ring
  have hlog : γ + ρ = Real.log (((2 * v : ℕ) : ℝ) / ((2 * u - 1 : ℕ) : ℝ)) := by
    have hratio : (v : ℝ) / ((u : ℝ) - 1 / 2) = ((2 * v : ℕ) : ℝ) / ((2 * u - 1 : ℕ) : ℝ) := by
      rw [hBcast]; push_cast; field_simp [hhalf.ne']
    rw [← hratio, Real.log_div (by exact_mod_cast hv.1 |> fun h ↦ lt_of_lt_of_le zero_lt_one h |>
      ne_of_gt) hhalf.ne']
    simp only [γ]; ring
  have hAle : ((2 * v : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith [hv.2]
  have hBle : ((2 * u - 1 : ℕ) : ℝ) ≤ 4 * x := by rw [hBcast]; linarith [hu.2]
  have hγ_nonpos : γ ≤ 0 := by
    have hle : ((2 * v : ℕ) : ℝ) / ((2 * u - 1 : ℕ) : ℝ) ≤ 4 * x :=
      (div_le_self hApos.le (by exact_mod_cast hB1)).trans hAle
    have hll : γ + ρ ≤ ρ := hlog ▸ Real.log_le_log (div_pos hApos hBpos) hle
    linarith
  have habs_γ : |γ| = -γ := abs_of_nonpos hγ_nonpos
  refine ⟨?_, ?_⟩
  · rw [habs_γ]
    constructor
    · intro hlt
      have hpos : 0 < Real.log (((2 * v : ℕ) : ℝ) / ((2 * u - 1 : ℕ) : ℝ)) := by linarith
      have hgt1 : 1 < ((2 * v : ℕ) : ℝ) / ((2 * u - 1 : ℕ) : ℝ) :=
        (Real.log_pos_iff (div_nonneg hApos.le hBpos.le)).1 hpos
      have hltNat : 2 * u - 1 < 2 * v := by exact_mod_cast (one_lt_div hBpos).1 hgt1
      omega
    · intro huv
      have hgt1 : 1 < ((2 * v : ℕ) : ℝ) / ((2 * u - 1 : ℕ) : ℝ) :=
        (one_lt_div hBpos).2 (by exact_mod_cast (show 2 * u - 1 < 2 * v by omega))
      have hpos : 0 < γ + ρ := hlog ▸ Real.log_pos hgt1
      linarith
  · rw [habs_γ, show -γ - ρ = -(γ + ρ) by ring, abs_neg, hlog]
    exact inv_le_abs_log_div_of_ne hA1 hB1 hAle hBle (by omega)

private theorem crossCondition_l1_bound {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ Real.log (4 * x) * x ^ 3 ∧
      (2 / Real.pi) * (1 + Real.log (Real.log (4 * x) * x ^ 3)) ≤ 3 * Real.log (2 * x) := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog4x_ge : 1 ≤ Real.log (4 * x) := by
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (8 : ℝ) ≤ 4 * x by linarith)
    linarith
  have hρT : 1 ≤ Real.log (4 * x) * x ^ 3 := by
    have hx3 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  refine ⟨hρT, ?_⟩
  have hlog_le : Real.log (4 * x) ≤ 2 * x := by
    have h := Real.log_div_self_le_half (show (0 : ℝ) ≤ 4 * x by linarith)
    rw [div_le_iff₀ (by linarith)] at h; linarith
  have hprod_le : Real.log (4 * x) * x ^ 3 ≤ (2 * x) ^ 4 / 8 := by
    have : Real.log (4 * x) * x ^ 3 ≤ (2 * x) * x ^ 3 := by gcongr
    linarith [show (2 * x) * x ^ 3 = (2 * x) ^ 4 / 8 by ring]
  have hlog_prod : Real.log (Real.log (4 * x) * x ^ 3) ≤ 4 * Real.log (2 * x) - 3 * Real.log 2 := by
    have h := Real.log_le_log (by positivity) hprod_le
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
    push_cast at h; linarith
  have h1add : 1 + Real.log (Real.log (4 * x) * x ^ 3) ≤ 4 * Real.log (2 * x) := by linarith
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have h8pi : 8 / Real.pi ≤ 3 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  calc
    (2 / Real.pi) * (1 + Real.log (Real.log (4 * x) * x ^ 3))
        ≤ (2 / Real.pi) * (4 * Real.log (2 * x)) := by gcongr
    _ = (8 / Real.pi) * Real.log (2 * x) := by ring
    _ ≤ 3 * Real.log (2 * x) := by gcongr

private theorem card_support_mul_pairs_le {x : ℝ} {w : ℕ → ℂ} {𝓜 : Finset ℕ}
    (hx : 2 ≤ x) (hw : ∀ n, w n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ x) :
    (((𝓜 ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun p ↦ w (p.1 * p.2) ≠ 0).card : ℝ) ≤
      x * (1 + Real.log x) := by
  have hx0 : 0 ≤ x := by linarith
  have hfl_pos : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 (by linarith)
  set S := (𝓜 ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun p ↦ w (p.1 * p.2) ≠ 0
  set T := (Finset.Ioc 0 ⌊x⌋₊).biUnion fun m ↦ (Finset.Icc 1 (⌊x⌋₊ / m)).image (m, ·)
  have hsub : S ⊆ T := by
    intro ⟨m, n⟩ hmn
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmn
    have hprod := hw (m * n) hmn.2
    have hprod_fl : m * n ≤ ⌊x⌋₊ := Nat.le_floor hprod.2
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hprod
      · exact hm
    have hm_le : m ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_right m hmn.1.2.1) hprod_fl
    have hn_le : n ≤ ⌊x⌋₊ / m := (Nat.le_div_iff_mul_le hm1).2 (by simpa [mul_comm] using hprod_fl)
    refine Finset.mem_biUnion.2 ⟨m, Finset.mem_Ioc.2 ⟨hm1, hm_le⟩, Finset.mem_image.2 ⟨n, ?_, rfl⟩⟩
    exact Finset.mem_Icc.2 ⟨hmn.1.2.1, hn_le⟩
  have hcard : S.card ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (⌊x⌋₊ / m) := by
    calc
      S.card ≤ T.card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, ((Finset.Icc 1 (⌊x⌋₊ / m)).image (m, ·)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (Finset.Icc 1 (⌊x⌋₊ / m)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (⌊x⌋₊ / m) := by simp
  have hcardR : (S.card : ℝ) ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, ((⌊x⌋₊ / m : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hfl_sum := TauCeti.sum_Ioc_natFloor_div_le_mul_harmonic hx0 ⌊x⌋₊
  have hharm : (harmonic ⌊x⌋₊ : ℝ) ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := harmonic_le_one_add_log ⌊x⌋₊
  have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hfl_pos) (Nat.floor_le hx0)
  calc
    (S.card : ℝ) ≤ x * (harmonic ⌊x⌋₊ : ℝ) := hcardR.trans hfl_sum
    _ ≤ x * (1 + Real.log x) := by gcongr; linarith

private theorem crossCondition_tail_bound {x : ℝ} (hx : 2 ≤ x) :
    x * (1 + Real.log x) * (16 / (Real.pi * x ^ 2)) ≤ 5 := by
  have hxpos : 0 < x := by linarith
  have hlog_half := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by linarith)
  rw [Real.log_div hxpos.ne' two_ne_zero] at hlog_half
  have hlog2 := Real.log_two_lt_d9
  have h1log : 1 + Real.log x ≤ 0.85 * x := by linarith
  have hnum : 16 * (1 + Real.log x) ≤ 5 * Real.pi * x := by nlinarith [Real.pi_gt_three, h1log]
  have heq : x * (1 + Real.log x) * (16 / (Real.pi * x ^ 2)) =
      (16 * (1 + Real.log x)) / (Real.pi * x) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hxpos.ne', hpi]
  rw [heq, div_le_iff₀ (mul_pos Real.pi_pos hxpos)]
  linarith

private def crossKernelIntegral (x : ℝ) (u v : ℕ) : ℂ :=
  let ρ := Real.log (4 * x)
  ∫ t in (-(x ^ 3))..(x ^ 3),
    Complex.exp (Complex.I *
      (((Real.log (v : ℝ) - Real.log ((u : ℝ) - 1 / 2) - ρ : ℝ) : ℂ) * (t : ℂ))) *
    (Real.sin (ρ * t) / (Real.pi * t) : ℂ)

private theorem bilinear_crossCondition_mainTerm_eq_integral (x : ℝ) (w : ℕ → ℂ) (𝓜 : Finset ℕ)
    (f g : ℕ → ℕ) (a b : ℕ → ℂ) :
    let ρ := Real.log (4 * x)
    let a' : ℝ → ℕ → ℂ := fun t m ↦
      if m ∈ 𝓜 then
        a m * Complex.exp (Complex.I * ((-(Real.log ((f m : ℝ) - 1 / 2) + ρ) * t : ℝ) : ℂ))
      else 0
    let b' : ℝ → ℕ → ℂ := fun t n ↦
      if n ∈ Finset.Icc 1 ⌊x⌋₊ then
        b n * Complex.exp (Complex.I * ((Real.log (g n : ℝ) * t : ℝ) : ℂ))
      else 0
    ∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n) * crossKernelIntegral x (f m) (g n) =
      ∫ t in (-(x ^ 3))..(x ^ 3),
        (∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a' t m * b' t n * w (m * n)) *
          (Real.sin (ρ * t) / (Real.pi * t) : ℂ) := by
  intro ρ a' b'
  let T := x ^ 3
  let K : ℝ → ℂ := fun t ↦ (Real.sin (ρ * t) / (Real.pi * t) : ℂ)
  let γ : ℕ → ℕ → ℝ := fun m n ↦ Real.log (g n : ℝ) - Real.log ((f m : ℝ) - 1 / 2) - ρ
  have hint_pair (m n : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ a m * b n * w (m * n) *
        (Complex.exp (Complex.I * ((γ m n : ℂ) * (t : ℂ))) * K t)) volume (-T) T :=
    (intervalIntegrable_exp_mul_sin_div (γ m n) ρ (-T) T).const_mul _
  have hinner (m : ℕ) :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n) * crossKernelIntegral x (f m) (g n) =
        ∫ t in (-T)..T, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          a m * b n * w (m * n) * (Complex.exp (Complex.I * ((γ m n : ℂ) * (t : ℂ))) * K t) := by
    simp_rw [crossKernelIntegral, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun n _ ↦ hint_pair m n]
  have hint_m (m : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        a m * b n * w (m * n) * (Complex.exp (Complex.I * ((γ m n : ℂ) * (t : ℂ))) * K t))
      volume (-T) T := by
    convert IntervalIntegrable.sum (Finset.Icc 1 ⌊x⌋₊) fun n _ ↦ hint_pair m n using 1
    ext t; simp only [Finset.sum_apply]
  refine (Finset.sum_congr rfl fun m _ ↦ hinner m).trans ?_
  rw [← intervalIntegral.integral_finsetSum fun m _ ↦ hint_m m]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [a', b', hm, hn, ↓reduceIte]
  have hexp :
      Complex.exp (Complex.I * ((-(Real.log ((f m : ℝ) - 1 / 2) + ρ) * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.log (g n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((γ m n : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; simp only [γ]; push_cast; ring
  rw [← hexp]; ring

private theorem bilinear_crossCondition_mainTerm_le {x Y : ℝ} {w : ℕ → ℂ} {𝓜 : Finset ℕ}
    {f g : ℕ → ℕ} (hx : 2 ≤ x)
    (hII : ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y)
    {a b : ℕ → ℂ} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        a m * b n * w (m * n) * crossKernelIntegral x (f m) (g n)‖ ≤ 3 * Y * Real.log (2 * x) := by
  let ρ := Real.log (4 * x)
  let T := x ^ 3
  have hY : 0 ≤ Y := by simpa using hII 0 0 (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hTpos : 0 < T := by positivity
  rw [bilinear_crossCondition_mainTerm_eq_integral x w 𝓜 f g a b]
  let a' : ℝ → ℕ → ℂ := fun t m ↦ if m ∈ 𝓜 then
    a m * Complex.exp (Complex.I * ((-(Real.log ((f m : ℝ) - 1 / 2) + ρ) * t : ℝ) : ℂ)) else 0
  let b' : ℝ → ℕ → ℂ := fun t n ↦ if n ∈ Finset.Icc 1 ⌊x⌋₊ then
    b n * Complex.exp (Complex.I * ((Real.log (g n : ℝ) * t : ℝ) : ℂ)) else 0
  have hnorm_le : ∀ t ∈ Set.Ioc (-T) T,
      ‖(∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a' t m * b' t n * w (m * n)) *
          (Real.sin (ρ * t) / (Real.pi * t) : ℂ)‖ ≤
        Y * (|Real.sin (ρ * t)| / (Real.pi * |t|)) := by
    intro t _
    have ha' (m : ℕ) : ‖a' t m‖ ≤ 1 := by
      by_cases hm : m ∈ 𝓜
      · simp only [a', hm, ↓reduceIte, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
        exact ha m hm
      · simp only [a', hm, ↓reduceIte, norm_zero, zero_le_one]
    have hb' (n : ℕ) : ‖b' t n‖ ≤ 1 := by
      by_cases hn : n ∈ Finset.Icc 1 ⌊x⌋₊
      · simp only [b', hn, ↓reduceIte, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
        exact hb n hn
      · simp only [b', hn, ↓reduceIte, norm_zero, zero_le_one]
    have hKt : ‖(Real.sin (ρ * t) / (Real.pi * t) : ℂ)‖ = |Real.sin (ρ * t)| / (Real.pi * |t|) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, abs_of_pos Real.pi_pos]
    rw [norm_mul, hKt]
    exact mul_le_mul_of_nonneg_right (hII (a' t) (b' t) ha' hb') (by positivity)
  have hl1 := crossCondition_l1_bound hx
  calc
    ‖∫ t in (-T)..T, (∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a' t m * b' t n * w (m * n)) *
        (Real.sin (ρ * t) / (Real.pi * t) : ℂ)‖
        ≤ ∫ t in (-T)..T, Y * (|Real.sin (ρ * t)| / (Real.pi * |t|)) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith) (.of_forall hnorm_le)
            ((intervalIntegrable_abs_sin_mul_div ρ (-T) T).const_mul Y)
    _ = Y * ∫ t in (-T)..T, |Real.sin (ρ * t)| / (Real.pi * |t|) :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ Y * ((2 / Real.pi) * (1 + Real.log (ρ * T))) :=
          mul_le_mul_of_nonneg_left (integral_abs_sin_div_le hl1.1) hY
    _ ≤ Y * (3 * Real.log (2 * x)) := mul_le_mul_of_nonneg_left hl1.2 hY
    _ = 3 * Y * Real.log (2 * x) := by ring

private theorem bilinear_crossCondition_errTerm_pointwise {x : ℝ} {u v : ℕ}
    (hx : 2 ≤ x) (hu : 1 ≤ u ∧ (u : ℝ) ≤ 2 * x) (hv : 1 ≤ v ∧ (v : ℝ) ≤ 2 * x) :
    ‖(if u ≤ v then (1 : ℂ) else 0) - crossKernelIntegral x u v‖ ≤ 16 / (Real.pi * x ^ 2) := by
  let ρ := Real.log (4 * x)
  let T := x ^ 3
  have hρnn : 0 ≤ ρ := Real.log_nonneg (by linarith)
  have hTpos : 0 < T := by positivity
  have hspec := crossCondition_freq_spec hu hv
  set γ := Real.log (v : ℝ) - Real.log ((u : ℝ) - 1 / 2) - ρ
  have hgap_pos : 0 < 1 / (4 * x) := by positivity
  have hγne : |γ| ≠ ρ := sub_ne_zero.1 (abs_pos.1 (hgap_pos.trans_le hspec.2))
  have hind : (if u ≤ v then (1 : ℂ) else 0) = if |γ| < ρ then (1 : ℂ) else 0 := by
    simp only [← hspec.1]; rfl
  rw [crossKernelIntegral, hind, norm_sub_rev]
  refine (norm_integral_exp_mul_sin_div_sub_indicator_le hρnn hTpos hγne).trans ?_
  have hdiv : 4 / (Real.pi * T * |(|γ| - ρ)|) ≤ 4 / (Real.pi * T * (1 / (4 * x))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hspec.2 (by positivity))
  exact hdiv.trans_eq (by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hxne : x ≠ 0 := by linarith
    simp only [T]; field_simp; ring)

private theorem bilinear_crossCondition_errTerm_le {x W : ℝ} {w : ℕ → ℂ} {𝓜 : Finset ℕ}
    {f g : ℕ → ℕ} (hx : 2 ≤ x) (hw : ∀ n, w n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ x) (hW : ∀ n, ‖w n‖ ≤ W)
    (hf : ∀ m ∈ 𝓜, 1 ≤ f m ∧ (f m : ℝ) ≤ 2 * x)
    (hg : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 ≤ g n ∧ (g n : ℝ) ≤ 2 * x)
    {a b : ℕ → ℂ} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((if f m ≤ g n then (1 : ℂ) else 0) - crossKernelIntegral x (f m) (g n)) *
        (a m * b n * w (m * n))‖ ≤ 5 * W := by
  have hWnn : 0 ≤ W := (norm_nonneg (w 0)).trans (hW 0)
  let err : ℕ → ℕ → ℂ := fun m n ↦
    ((if f m ≤ g n then (1 : ℂ) else 0) - crossKernelIntegral x (f m) (g n)) *
      (a m * b n * w (m * n))
  set S := (𝓜 ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun p ↦ w (p.1 * p.2) ≠ 0
  have hrew : ∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, err m n = ∑ p ∈ S, err p.1 p.2 := by
    rw [← Finset.sum_product']
    exact (Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ w (p.1 * p.2) ≠ 0)
      fun p _ hne hw0 ↦ hne (by simp [err, hw0])).symm
  have hterm (p : ℕ × ℕ) (hp : p ∈ S) : ‖err p.1 p.2‖ ≤ 16 / (Real.pi * x ^ 2) * W := by
    have hm : p.1 ∈ 𝓜 := (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
    have hn : p.2 ∈ Finset.Icc 1 ⌊x⌋₊ := (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
    have hker := bilinear_crossCondition_errTerm_pointwise hx (hf p.1 hm) (hg p.2 hn)
    have hcoef : ‖a p.1 * b p.2 * w (p.1 * p.2)‖ ≤ W := by
      rw [norm_mul, norm_mul]
      have : ‖a p.1‖ * ‖b p.2‖ * ‖w (p.1 * p.2)‖ ≤ 1 * 1 * W := by
        gcongr; exacts [ha p.1 hm, hb p.2 hn, hW _]
      linarith
    rw [show err p.1 p.2 = _ from rfl, norm_mul]
    exact mul_le_mul hker hcoef (norm_nonneg _) (by positivity)
  rw [show (∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, _) = ∑ p ∈ S, err p.1 p.2 from hrew]
  calc
    ‖∑ p ∈ S, err p.1 p.2‖ ≤ ∑ p ∈ S, ‖err p.1 p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, (16 / (Real.pi * x ^ 2) * W) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (16 / (Real.pi * x ^ 2)) * W := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ x * (1 + Real.log x) * (16 / (Real.pi * x ^ 2)) * W := by
        gcongr; exact card_support_mul_pairs_le hx hw
    _ ≤ 5 * W := mul_le_mul_of_nonneg_right (crossCondition_tail_bound hx) hWnn

/-- **Removal of a cross-condition**: Type II information `Y` on `𝓜` gives the bound
`3 Y log (2 x) + 5 W` for the bilinear sum restricted to `f m ≤ g n`. -/
theorem bilinear_crossCondition {x Y W : ℝ} {w : ℕ → ℂ} {𝓜 : Finset ℕ} {f g : ℕ → ℕ}
    (hx : 2 ≤ x) (hw : ∀ n, w n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ x) (hW : ∀ n, ‖w n‖ ≤ W)
    (hII : ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y)
    (hf : ∀ m ∈ 𝓜, 1 ≤ f m ∧ (f m : ℝ) ≤ 2 * x)
    (hg : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 ≤ g n ∧ (g n : ℝ) ≤ 2 * x)
    {a b : ℕ → ℂ} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if f m ≤ g n then a m * b n * w (m * n) else 0‖ ≤
      3 * Y * Real.log (2 * x) + 5 * W := by
  have hdecomp :
      (∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if f m ≤ g n then a m * b n * w (m * n) else 0) =
        (∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          a m * b n * w (m * n) * crossKernelIntegral x (f m) (g n)) +
        (∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((if f m ≤ g n then (1 : ℂ) else 0) - crossKernelIntegral x (f m) (g n)) *
            (a m * b n * w (m * n))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add
    (bilinear_crossCondition_mainTerm_le hx hII ha hb)
    (bilinear_crossCondition_errTerm_le hx hw hW hf hg ha hb))

/-! ### Reflection of the Type II range -/

private theorem mem_Ioc_of_mem_reflected {x U V : ℝ} {m n : ℕ} (hV : 0 < V)
    (hmpos : 0 < m) (hprod : x / 2 < ((n * m : ℕ) : ℝ) ∧ ((n * m : ℕ) : ℝ) ≤ x)
    (hmb : x / V ≤ (m : ℝ) ∧ (m : ℝ) ≤ x / (2 * U)) :
    n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊ := by
  have hxpos : 0 < x := by linarith [hprod.1, hprod.2]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hUpos : 0 < U := by
    by_contra hUle
    push Not at hUle
    have hdiv_le : x / (2 * U) ≤ 0 := by
      rcases hUle.eq_or_lt with rfl | hUlt
      · simp
      · exact (div_neg_of_pos_of_neg hxpos (by linarith)).le
    linarith [hmb.2]
  have hUn : U < (n : ℝ) := by
    have h1 : 2 * U * (m : ℝ) ≤ x := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * U)).1 hmb.2
      linarith
    have h2 : x / 2 < (n : ℝ) * (m : ℝ) := by exact_mod_cast hprod.1
    nlinarith
  have hnV : (n : ℝ) ≤ V := by
    have h1 : x ≤ (m : ℝ) * V := (div_le_iff₀ hV).1 hmb.1
    have h2 : (n : ℝ) * (m : ℝ) ≤ x := by exact_mod_cast hprod.2
    nlinarith
  refine Finset.mem_Ioc.2 ⟨?_, Nat.le_floor hnV⟩
  have hflU : (⌊U⌋₊ : ℝ) < n := (Nat.floor_le hUpos.le).trans_lt hUn
  exact_mod_cast hflU

private theorem typeII_reflection_inner_eq {R : Type*} [CommSemiring R]
    {x : ℝ} {w a b : ℕ → R} {𝓜 : Finset ℕ}
    (hw : ∀ n, w n ≠ 0 → x / 2 < (n : ℝ) ∧ (n : ℝ) ≤ x) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
    ∑ m ∈ 𝓜, a m * b n * w (m * n) =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        (if n ∈ Finset.Icc 1 ⌊x⌋₊ then b n else 0) * (if m ∈ 𝓜 then a m else 0) * w (n * m) := by
  refine Finset.sum_bij_ne_zero (fun m _ _ ↦ m) ?_ ?_ ?_ ?_
  · intro m _ hnz
    have hprod := hw (m * n) fun h ↦ hnz (by simp [h])
    have hxpos : 0 < x := by linarith [hprod.1, hprod.2]
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hprod; linarith
      · exact hm
    have hm_le : m ≤ ⌊x⌋₊ :=
      le_trans (Nat.le_mul_of_pos_right m (Finset.mem_Icc.1 hn).1) (Nat.le_floor hprod.2)
    exact Finset.mem_Icc.2 ⟨hm1, hm_le⟩
  · intro _ _ _ _ _ _ h; exact h
  · intro m _ hnz
    have hm𝓜 : m ∈ 𝓜 := by by_contra hnot; exact hnz (by simp [hnot])
    refine ⟨m, hm𝓜, fun h ↦ hnz ?_, rfl⟩
    simp only [hm𝓜, hn, ↓reduceIte]
    rw [mul_comm (b n) (a m), mul_comm n m]
    exact h
  · intro m hm _
    simp only [hm, hn, ↓reduceIte]
    rw [mul_comm (b n) (a m), mul_comm n m]

/-- **Reflection of the Type II range** (arbitrary subset form): if `w` is supported in
`(x / 2, x]` and Type II information `Y` holds on `(U, V]`, then the same bound `Y` holds on any
finite set `𝓜` contained in `[x / V, x / (2 U)]`. -/
theorem typeII_reflection_of_subset {R : Type*} [SeminormedCommRing R]
    {x U V Y : ℝ} {w : ℕ → R} {𝓜 : Finset ℕ} (hV : 0 < V)
    (hw : ∀ n, w n ≠ 0 → x / 2 < (n : ℝ) ∧ (n : ℝ) ≤ x)
    (h𝓜 : ∀ m ∈ 𝓜, x / V ≤ (m : ℝ) ∧ (m : ℝ) ≤ x / (2 * U))
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y)
    {a b : ℕ → R} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y := by
  let a' : ℕ → R := fun m ↦ if m ∈ 𝓜 then a m else 0
  let b' : ℕ → R := fun n ↦ if n ∈ Finset.Icc 1 ⌊x⌋₊ then b n else 0
  have ha' : ∀ m, ‖a' m‖ ≤ 1 := fun m ↦ by
    by_cases hm : m ∈ 𝓜
    · simp only [a', hm, ↓reduceIte]; exact ha m hm
    · simp only [a', hm, ↓reduceIte, norm_zero, zero_le_one]
  have hb' : ∀ n, ‖b' n‖ ≤ 1 := fun n ↦ by
    by_cases hn : n ∈ Finset.Icc 1 ⌊x⌋₊
    · simp only [b', hn, ↓reduceIte]; exact hb n hn
    · simp only [b', hn, ↓reduceIte, norm_zero, zero_le_one]
  have hsum :
      ∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n) =
        ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, b' n * a' m * w (n * m) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun n hn ↦ typeII_reflection_inner_eq hw hn]
    refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n) ?_ ?_ ?_ ?_
    · intro n _ hnz
      obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hm𝓜 : m ∈ 𝓜 := by by_contra hnot; exact hm0 (by simp only [hnot, ↓reduceIte,
        mul_zero, zero_mul])
      exact mem_Ioc_of_mem_reflected hV (Finset.mem_Icc.1 hm).1
        (hw (n * m) fun h ↦ hm0 (by simp [h])) (h𝓜 m hm𝓜)
    · intro _ _ _ _ _ _ h; exact h
    · intro n _ hnz
      obtain ⟨m, _, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hnI : n ∈ Finset.Icc 1 ⌊x⌋₊ := by by_contra hnot; exact hm0 (by
        simp only [b', hnot, ↓reduceIte, zero_mul])
      exact ⟨n, hnI, hnz, rfl⟩
    · intro _ _ _; rfl
  rw [hsum]
  exact hII b' a' hb' ha'

/-- **Reflection of the Type II range**: if `w` is supported in `(x / 2, x]` and Type II
information `Y` holds on `Ioc ⌊U⌋₊ ⌊V⌋₊`, then the same bound `Y` holds on
`Icc ⌈x / V⌉₊ ⌊x / (2 * U)⌋₊`. -/
theorem typeII_reflection {R : Type*} [SeminormedCommRing R]
    {x U V Y : ℝ} {w : ℕ → R} (hV : 0 < V)
    (hw : ∀ n, w n ≠ 0 → x / 2 < (n : ℝ) ∧ (n : ℝ) ≤ x)
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y)
    {a b : ℕ → R} (ha : ∀ m ∈ Finset.Icc ⌈x / V⌉₊ ⌊x / (2 * U)⌋₊, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ Finset.Icc ⌈x / V⌉₊ ⌊x / (2 * U)⌋₊, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤
      Y := by
  rcases le_or_gt x 0 with hx | hx
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    have hY : 0 ≤ Y := by simpa using hII 0 0 (fun _ ↦ by simp) (fun _ ↦ by simp)
    simpa [hfl] using hY
  rcases le_or_gt U 0 with hU | hU
  · have hfl : ⌊x / (2 * U)⌋₊ = 0 := by
      refine Nat.floor_eq_zero.2 ?_
      rcases hU.eq_or_lt with rfl | hUlt
      · simp
      · exact (div_neg_of_pos_of_neg hx (by linarith)).trans zero_lt_one
    have hY : 0 ≤ Y := by simpa using hII 0 0 (fun _ ↦ by simp) (fun _ ↦ by simp)
    have hzero :
        ∑ m ∈ Finset.Icc ⌈x / V⌉₊ ⌊x / (2 * U)⌋₊,
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      have hm0 : m = 0 := Nat.le_zero.1 ((Finset.mem_Icc.1 hm).2.trans_eq hfl)
      have hw0 : w 0 = 0 := by
        by_contra hne
        have := (hw 0 hne).1
        simp at this; linarith
      simp [hm0, hw0]
    simpa [hzero] using hY
  refine typeII_reflection_of_subset hV hw (fun m hm ↦ ?_) hII ha hb
  have hm' := Finset.mem_Icc.1 hm
  exact ⟨(Nat.le_ceil _).trans (mod_cast hm'.1),
    (Nat.le_floor_iff (by positivity)).1 hm'.2⟩

end TauCeti.PrimeDetectingSieve
