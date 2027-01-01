/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Gamma factors on horizontal rays

For Mellin–Barnes loops one needs to multiply estimates for factors with different
real slopes. We separate the terms in the logarithmic size proportional to
`t log t`, `t` and `log t`, retaining the linear term even when the leading terms cancel.
The convention `Real.log (-b) = Real.log b` lets the same expression cover both directions.

* `Complex.isTheta_Gamma_add_mul_ofReal` gives two-sided bounds away from the pole row
  on leftward rays, and for every shift on rightward rays.
* `Complex.isBigO_inv_Gamma_add_mul_ofReal` allows even a leftward ray through the zeros
  of reciprocal Gamma. This matters for denominator factors in the loop integral.

Uniform versions over bounded sets of shifts are given by
`Complex.exists_norm_Gamma_add_ofReal_le`,
`Complex.exists_norm_inv_Gamma_add_ofReal_le` and
`Complex.exists_norm_inv_Gamma_sub_ofReal_le`. Multiplying the reciprocal bounds gives the
uniform polynomial bound `Complex.exists_norm_inv_Gamma_add_mul_inv_Gamma_sub_le`.

The estimates use shifted sector Stirling
(`Complex.isEquivalent_Gamma_add_cobounded_sector`) and Euler reflection, as in the
horizontal estimates of Paris–Kaminski, *Asymptotics and Mellin–Barnes Integrals*,
§2.4, (2.4.5) and Lemma 2.5.
-/

public section

open Asymptotics Filter
open scoped Real

namespace Complex

/-- Shifted Stirling on the positive real axis, with the weight separated from the
variable in the logarithm. -/
private theorem isTheta_Gamma_add_mul_ofReal_of_pos (a : ℂ) {b : ℝ} (hb : 0 < b) :
    (fun t : ℝ => Gamma (a + b * (t : ℂ))) =Θ[atTop] fun t =>
      Real.exp (b * t * Real.log t + b * (Real.log b - 1) * t + (a.re - 1 / 2) * Real.log t) := by
  have ht := tendsto_ofReal_atTop_cobounded_sector (half_le_self Real.pi_nonneg)
  have hs := (isEquivalent_Gamma_add_cobounded_sector a (half_pos Real.pi_pos)).comp_tendsto
    (ht.comp (tendsto_id.const_mul_atTop hb))
  have he := hs.congr_left (w := fun t : ℝ => Gamma (a + b * (t : ℂ)))
    (.of_forall fun t => by simp [Function.comp_apply, add_comm])
  let C := Real.sqrt (2 * π) * Real.exp ((a.re - 1 / 2) * Real.log b)
  refine he.isTheta.trans (IsTheta.trans ?_ (IsTheta.const_mul_left
    (c := C) (by unfold C; positivity) (isTheta_refl _ _)))
  apply IsTheta.of_norm_eventuallyEq
  filter_upwards [eventually_gt_atTop 0] with t ht'
  simp only [Function.comp_apply, id_eq, norm_mul, norm_exp, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← ofReal_log (mul_pos hb ht').le]
  unfold C
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  simp only [sub_re, mul_re, add_re, ofReal_re, ofReal_im, mul_zero, sub_zero, div_ofNat_re,
    one_re, Real.log_mul hb.ne' ht'.ne']
  ring

private theorem inv_Gamma_reflection_eventually (a : ℂ) {b : ℝ} (hb : b < 0) :
    (fun t : ℝ => (Gamma (a + b * (t : ℂ)))⁻¹) =ᶠ[atTop] fun t =>
      sin (π * (a + b * (t : ℂ))) / π * Gamma (1 - a + (-b : ℝ) * (t : ℂ)) := by
  filter_upwards [(tendsto_id.const_mul_atTop (neg_pos.mpr hb)).eventually
    (eventually_gt_atTop (a.re - 1))] with t ht
  have h : 0 < (1 - (a + b * (t : ℂ))).re := by
    simp only [id_eq] at ht
    simp only [sub_re, one_re, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    linarith
  rw [← inv_Gamma_mul_inv_Gamma_one_sub, ofReal_neg,
    show 1 - a + -((b : ℝ) : ℂ) * t = 1 - (a + b * (t : ℂ)) by ring,
    mul_assoc, inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos h), mul_one]

private theorem stirlingExponent_reflection (a : ℂ) (b t : ℝ) :
    -b * t * Real.log t + -b * (Real.log (-b) - 1) * t + ((1 - a).re - 1 / 2) * Real.log t =
      -(b * t * Real.log t + b * (Real.log b - 1) * t + (a.re - 1 / 2) * Real.log t) := by
  rw [Real.log_neg_eq_log, sub_re, one_re]
  ring

/-- Two-sided horizontal Stirling estimate for a nonzero signed slope. Only the
negative direction requires a nonreal shift to avoid the poles. -/
theorem isTheta_Gamma_add_mul_ofReal {a : ℂ} {b : ℝ} (hb : b ≠ 0) (ha : b < 0 → a.im ≠ 0) :
    (fun t : ℝ => Gamma (a + b * (t : ℂ))) =Θ[atTop] fun t =>
      Real.exp (b * t * Real.log t + b * (Real.log b - 1) * t + (a.re - 1 / 2) * Real.log t) := by
  rcases hb.lt_or_gt with h | h
  · have hs := isTheta_sin_pi_mul_add_mul_ofReal_div_pi (l := atTop) (ha h) b
    have hr := (hs.mul (isTheta_Gamma_add_mul_ofReal_of_pos (1 - a) (neg_pos.mpr h))).inv
    refine (IsTheta.of_norm_eventuallyEq_norm ?_).trans (hr.trans
      (IsTheta.of_norm_eventuallyEq ?_))
    · filter_upwards [inv_Gamma_reflection_eventually a h] with t ht
      rw [← ht, inv_inv]
    · filter_upwards with t
      simp only [one_mul, stirlingExponent_reflection, Real.exp_neg, inv_inv,
        Real.norm_eq_abs, Real.abs_exp]
  · exact isTheta_Gamma_add_mul_ofReal_of_pos a h

/-- Upper bound on reciprocal Gamma along either horizontal direction, including
the real axis where the function can have infinitely many zeros. -/
theorem isBigO_inv_Gamma_add_mul_ofReal (a : ℂ) {b : ℝ} (hb : b ≠ 0) :
    (fun t : ℝ => (Gamma (a + b * (t : ℂ)))⁻¹) =O[atTop] fun t =>
      Real.exp (-(b * t * Real.log t + b * (Real.log b - 1) * t +
        (a.re - 1 / 2) * Real.log t)) := by
  rcases hb.lt_or_gt with h | h
  · have hr := (isBigO_sin_pi_mul_add_mul_ofReal_div_pi (l := atTop) a b).mul
      (isTheta_Gamma_add_mul_ofReal_of_pos (1 - a) (neg_pos.mpr h)).1
    refine hr.congr' (inv_Gamma_reflection_eventually a h).symm ?_
    filter_upwards with t
    simp only [one_mul, stirlingExponent_reflection]
  · simpa only [Real.exp_neg] using (isTheta_Gamma_add_mul_ofReal_of_pos a h).inv.1

private lemma abs_log_norm_sub_le {z a : ℂ} {t R : ℝ} (hz : z = a + t)
    (ha : ‖a‖ ≤ R) (ht : 2 * R + 2 ≤ t) :
    |Real.log ‖z‖ - Real.log t| ≤ 2 * R / t ∧ t / 2 ≤ ‖z‖ ∧ 0 < ‖z‖ := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  have ht0 : 0 < t := by linarith
  have hdiff : |‖z‖ - t| ≤ R := by
    have := abs_norm_sub_norm_le z (t : ℂ)
    have e : z - t = a := by rw [hz]; ring
    rw [e, norm_real, Real.norm_of_nonneg ht0.le] at this
    exact this.trans ha
  have hlow : t / 2 ≤ ‖z‖ := by linarith [(abs_le.mp hdiff).1]
  have hz0 : 0 < ‖z‖ := by linarith
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, hlow, hz0⟩
  · have h := Real.log_le_sub_one_of_pos (div_pos ht0 hz0)
    rw [Real.log_div ht0.ne' hz0.ne'] at h
    have h2 : t / ‖z‖ - 1 ≤ 2 * R / t := by
      rw [div_sub_one hz0.ne', div_le_div_iff₀ hz0 ht0]
      have : t - ‖z‖ ≤ R := by linarith [(abs_le.mp hdiff).1]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hz0 ht0)
    rw [Real.log_div hz0.ne' ht0.ne'] at h
    have h2 : ‖z‖ / t - 1 ≤ 2 * R / t := by
      rw [div_sub_one ht0.ne', div_le_div_iff_of_pos_right ht0]
      linarith [(abs_le.mp hdiff).2]
    linarith

/-- Stirling's remainder is uniformly bounded in the right half-plane away from the origin. -/
private lemma norm_stirlingRemainder_le_one {z : ℂ} (hre : 0 < z.re) (h1 : 1 ≤ ‖z‖) :
    ‖TauCeti.stirlingRemainder z‖ ≤ 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hre
  have harg : |arg z| ≤ π - π / 2 := by
    have := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    linarith
  have h := TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le
    (show 0 < π / 2 by positivity) harg hz0
  refine h.le.trans ?_
  have hs : Real.sin (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four]
  rw [hs]
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h2]
  apply (div_le_one (by positivity)).mpr
  nlinarith

private lemma abs_re_stirling_sub_le {R : ℝ} {a : ℂ} {t : ℝ}
    (ha : ‖a‖ ≤ R) (ht : 2 * R + 2 ≤ t) :
    |(((a + t) - 1 / 2) * log (a + t) - (a + t) +
        TauCeti.stirlingRemainder (a + t)).re -
      (t * Real.log t - t + (a.re - 1 / 2) * Real.log t)| ≤
      2 * R + 2 * R * (R + 1 / 2) + R * π + R + 1 := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  let D := 2 * R + 2 * R * (R + 1 / 2) + R * π + R + 1
  let z : ℂ := a + t
  obtain ⟨hlog, hlow, _⟩ := abs_log_norm_sub_le (z := z) rfl ha ht
  have ht1 : 1 ≤ t := by linarith
  have hare : |a.re| ≤ R := (abs_re_le_norm a).trans ha
  have haim : |a.im| ≤ R := (abs_im_le_norm a).trans ha
  have hre : 0 < z.re := by
    simp only [z, add_re, ofReal_re]
    linarith [(abs_le.mp hare).1]
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hrem := norm_stirlingRemainder_le_one hre hz1
  let W := (z - 1 / 2) * log z - z + TauCeti.stirlingRemainder z
  let L := t * Real.log t - t + (a.re - 1 / 2) * Real.log t
  have hdiff : W.re - L =
      (z.re - 1 / 2) * (Real.log ‖z‖ - Real.log t) - a.im * arg z - a.re +
        (TauCeti.stirlingRemainder z).re := by
    simp [W, L, z, mul_re, log_re, log_im]
    ring
  have hb1 : |(z.re - 1 / 2) * (Real.log ‖z‖ - Real.log t)| ≤
      2 * R + 2 * R * (R + 1 / 2) := by
    rw [abs_mul]
    have hzre : |z.re - 1 / 2| ≤ t + R + 1 / 2 := by
      simp only [z, add_re, ofReal_re]
      rw [abs_le] at hare ⊢
      constructor <;> linarith
    calc |z.re - 1 / 2| * |Real.log ‖z‖ - Real.log t|
        ≤ (t + R + 1 / 2) * (2 * R / t) := by gcongr
      _ = 2 * R + (R + 1 / 2) * (2 * R) / t := by field_simp; ring
      _ ≤ 2 * R + (R + 1 / 2) * (2 * R) / 1 := by gcongr
      _ = 2 * R + 2 * R * (R + 1 / 2) := by ring
  have hb2 : |a.im * arg z| ≤ R * π := by
    rw [abs_mul]
    gcongr
    exact abs_arg_le_pi z
  have hb3 : |(TauCeti.stirlingRemainder z).re| ≤ 1 := (abs_re_le_norm _).trans hrem
  have hW : |W.re - L| ≤ D := by
    rw [hdiff]
    dsimp [D]
    have := abs_add_le
      ((z.re - 1 / 2) * (Real.log ‖z‖ - Real.log t) - a.im * arg z - a.re)
      (TauCeti.stirlingRemainder z).re
    have := abs_sub ((z.re - 1 / 2) * (Real.log ‖z‖ - Real.log t) - a.im * arg z) a.re
    have := abs_sub ((z.re - 1 / 2) * (Real.log ‖z‖ - Real.log t)) (a.im * arg z)
    linarith
  exact hW

private lemma exists_uniform_stirling (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * R + 2 ≤ t →
      ‖Gamma (a + t)‖ ≤
          C * Real.exp (t * Real.log t - t + (a.re - 1 / 2) * Real.log t) ∧
      ‖(Gamma (a + t))⁻¹‖ ≤
          C * Real.exp (-(t * Real.log t - t + (a.re - 1 / 2) * Real.log t)) := by
  let D := 2 * R + 2 * R * (R + 1 / 2) + R * π + R + 1
  let S := Real.sqrt (2 * π)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(S + S⁻¹) * Real.exp D, by positivity, ?_⟩
  intro a ha t ht
  let z : ℂ := a + t
  let W := (z - 1 / 2) * log z - z + TauCeti.stirlingRemainder z
  let L := t * Real.log t - t + (a.re - 1 / 2) * Real.log t
  have hW : |W.re - L| ≤ D := abs_re_stirling_sub_le ha ht
  have hre : 0 < z.re := by
    simp only [z, add_re, ofReal_re]
    linarith [(abs_le.mp ((abs_re_le_norm a).trans ha)).1]
  have hG : Gamma (a + t) = (S : ℂ) * cexp W :=
    TauCeti.Gamma_eq_sqrt_two_pi_mul_exp (mem_slitPlane_iff.mpr (Or.inl hre))
  constructor
  · rw [hG, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hS.le]
    have : W.re ≤ D + L := by linarith [(abs_le.mp hW).2]
    calc S * Real.exp W.re ≤ S * Real.exp (D + L) := by gcongr
      _ = S * Real.exp D * Real.exp L := by rw [Real.exp_add]; ring
      _ ≤ (S + S⁻¹) * Real.exp D * Real.exp L := by
        gcongr
        linarith [inv_pos.mpr hS]
  · rw [hG, norm_inv, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hS.le,
      mul_inv, ← Real.exp_neg]
    have : -W.re ≤ D + -L := by linarith [(abs_le.mp hW).1]
    calc S⁻¹ * Real.exp (-W.re) ≤ S⁻¹ * Real.exp (D + -L) := by gcongr
      _ = S⁻¹ * Real.exp D * Real.exp (-L) := by rw [Real.exp_add]; ring
      _ ≤ (S + S⁻¹) * Real.exp D * Real.exp (-L) := by gcongr; linarith

private lemma exists_uniform_inv_Gamma (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * (R + 1) + 2 ≤ t →
      ‖(Gamma (a + t))⁻¹‖ ≤
          C * Real.exp (-(t * Real.log t - t + (a.re - 1 / 2) * Real.log t)) ∧
      ‖(Gamma (a - t))⁻¹‖ ≤
          C * Real.exp (t * Real.log t - t + (1 / 2 - a.re) * Real.log t) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_stirling (R + 1) (by linarith)
  let E := Real.exp (π * R)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  refine ⟨C * E, by positivity, ?_⟩
  intro a ha t ht
  have ha1 : ‖a‖ ≤ R + 1 := by linarith
  have hna : ‖1 - a‖ ≤ R + 1 := by
    calc ‖1 - a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ R + 1 := by simp; linarith
  constructor
  · refine (h a ha1 t ht).2.trans ?_
    gcongr
    exact le_mul_of_one_le_right hC hE
  · have hre : 0 < (1 - a + t).re := by
      have := (abs_le.mp ((abs_re_le_norm a).trans ha)).2
      simp
      linarith
    have hg : Gamma (1 - (a - t)) ≠ 0 := by
      apply Gamma_ne_zero_of_re_pos
      convert hre using 2
      ring
    have hrefl := inv_Gamma_mul_inv_Gamma_one_sub (a - t)
    have heq : (Gamma (a - t))⁻¹ =
        sin (π * (a - t)) / π * Gamma (1 - a + t) := by
      rw [← hrefl, show 1 - a + (t : ℂ) = 1 - (a - t) by ring]
      field_simp
    rw [heq, norm_mul, norm_div]
    have hsin : ‖sin (π * (a - t))‖ ≤ E := by
      refine (norm_sin_le_exp_abs_im _).trans ?_
      apply Real.exp_le_exp.mpr
      simp only [mul_im, ofReal_re, ofReal_im, sub_im, zero_mul, add_zero, sub_zero]
      rw [abs_mul, abs_of_pos Real.pi_pos]
      gcongr
      exact (abs_im_le_norm a).trans ha
    have hπ : 1 ≤ ‖(π : ℂ)‖ := by
      rw [norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      linarith [Real.two_le_pi]
    have hratio : ‖sin (π * (a - t))‖ / ‖(π : ℂ)‖ ≤ E := by
      calc ‖sin (π * (a - t))‖ / ‖(π : ℂ)‖ ≤ E / 1 := by gcongr
        _ = E := div_one E
    have hgb := (h (1 - a) hna t ht).1
    rw [show (1 - a).re - 1 / 2 = 1 / 2 - a.re by simp; ring] at hgb
    calc ‖sin (π * (a - t))‖ / ‖(π : ℂ)‖ * ‖Gamma (1 - a + t)‖
        ≤ E * (C * Real.exp (t * Real.log t - t + (1 / 2 - a.re) * Real.log t)) := by
          gcongr
      _ = C * E * Real.exp (t * Real.log t - t + (1 / 2 - a.re) * Real.log t) := by ring

/-- Stirling's upper bound for the Gamma function, uniformly for bounded shifts far to the
right. -/
theorem exists_norm_Gamma_add_ofReal_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * R + 2 ≤ t →
      ‖Gamma (a + t)‖ ≤
        C * Real.exp (t * Real.log t - t + (a.re - 1 / 2) * Real.log t) := by
  by_cases hR : 0 ≤ R
  · obtain ⟨C, hC, h⟩ := exists_uniform_stirling R hR
    exact ⟨C, hC, fun a ha t ht ↦ (h a ha t ht).1⟩
  · exact ⟨0, le_rfl, fun a ha ↦ (hR ((norm_nonneg a).trans ha)).elim⟩

/-- Stirling's upper bound for reciprocal Gamma far to the right, uniformly for bounded shifts. -/
theorem exists_norm_inv_Gamma_add_ofReal_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * R + 2 ≤ t →
      ‖(Gamma (a + t))⁻¹‖ ≤
        C * Real.exp (-(t * Real.log t - t + (a.re - 1 / 2) * Real.log t)) := by
  by_cases hR : 0 ≤ R
  · obtain ⟨C, hC, h⟩ := exists_uniform_stirling R hR
    exact ⟨C, hC, fun a ha t ht ↦ (h a ha t ht).2⟩
  · exact ⟨0, le_rfl, fun a ha ↦ (hR ((norm_nonneg a).trans ha)).elim⟩

/-- Stirling's upper bound for reciprocal Gamma far to the left, uniformly for bounded shifts. -/
theorem exists_norm_inv_Gamma_sub_ofReal_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * (R + 1) + 2 ≤ t →
      ‖(Gamma (a - t))⁻¹‖ ≤
        C * Real.exp (t * Real.log t - t + (1 / 2 - a.re) * Real.log t) := by
  by_cases hR : 0 ≤ R
  · obtain ⟨C, hC, h⟩ := exists_uniform_inv_Gamma R hR
    exact ⟨C, hC, fun a ha t ht ↦ (h a ha t ht).2⟩
  · exact ⟨0, le_rfl, fun a ha ↦ (hR ((norm_nonneg a).trans ha)).elim⟩

private lemma exists_uniform_pair (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a c : ℂ, ‖a‖ ≤ R → ‖c‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 ≤ t →
        ‖((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹)‖ ≤ C * |t| ^ (1 - (a + c).re) ∧
        ‖(Gamma (a + (-t : ℝ)))⁻¹ * (Gamma (c - (-t : ℝ)))⁻¹‖ ≤
          C * |t| ^ (1 - (a + c).re) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_inv_Gamma_add_ofReal_le R
  obtain ⟨C₂, _, h₂⟩ := exists_norm_inv_Gamma_sub_ofReal_le R
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  have key : ∀ a c : ℂ, ‖a‖ ≤ R → ‖c‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 ≤ t →
        ‖((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹)‖ ≤ C * C * |t| ^ (1 - (a + c).re) := by
    intro a c ha hc t ht
    have ht0 : 0 < t := by linarith
    rw [norm_mul, abs_of_pos ht0, Real.rpow_def_of_pos ht0]
    calc ‖(Gamma (a + t))⁻¹‖ * ‖(Gamma (c - t))⁻¹‖
        ≤ (C * Real.exp (-(t * Real.log t - t + (a.re - 1 / 2) * Real.log t))) *
          (C * Real.exp (t * Real.log t - t + (1 / 2 - c.re) * Real.log t)) := by
            gcongr
            · exact ((h₁ a ha t (by linarith)).trans
                (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.exp_pos _).le))
            · exact ((h₂ c hc t ht).trans
                (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos _).le))
      _ = C * C * Real.exp (Real.log t * (1 - (a + c).re)) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]
            congr 2
            simp only [add_re]
            ring
  refine ⟨C * C, mul_nonneg hC hC, fun a c ha hc t ht ↦ ⟨key a c ha hc t ht, ?_⟩⟩
  have hneg : (Gamma (a + ((-t : ℝ) : ℂ)))⁻¹ * (Gamma (c - ((-t : ℝ) : ℂ)))⁻¹ =
      (Gamma (c + t))⁻¹ * (Gamma (a - t))⁻¹ := by
    simp only [ofReal_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  rw [hneg, add_comm a c]
  exact key c a hc ha t ht

/-- Uniform polynomial bound `C |t|^(1 - Re (a + c))` for `|t| > 2(R+1)+2`,
uniformly for `‖a‖, ‖c‖ ≤ R`. -/
theorem exists_norm_inv_Gamma_add_mul_inv_Gamma_sub_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a c : ℂ, ‖a‖ ≤ R → ‖c‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 < |t| →
        ‖(Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹‖ ≤ C * |t| ^ (1 - (a + c).re) := by
  by_cases hR : 0 ≤ R
  · obtain ⟨C, hC, hb⟩ := exists_uniform_pair R hR
    refine ⟨C, hC, ?_⟩
    intro a c ha hc t ht
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht ⊢
      simpa [abs_of_nonneg h0] using (hb a c ha hc t ht.le).1
    · rw [abs_of_neg h0] at ht ⊢
      have := (hb a c ha hc (-t) ht.le).2
      simpa [abs_of_neg h0] using this
  · exact ⟨0, le_rfl, fun a _ ha ↦ (hR ((norm_nonneg a).trans ha)).elim⟩

end Complex
