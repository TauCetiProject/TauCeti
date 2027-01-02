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
import TauCeti.Analysis.SpecialFunctions.Log.LogarithmicMean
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
(`Complex.isEquivalent_Gamma_add_cobounded_sector`), its log-modulus estimate and
Euler reflection, as in the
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

private lemma abs_log_norm_sub_le {a : ℂ} {t R : ℝ} (ha : ‖a‖ ≤ R)
    (ht : 2 * R + 2 ≤ t) :
    |Real.log ‖a + (t : ℂ)‖ - Real.log t| ≤ 2 * R / t ∧
      t / 2 ≤ ‖a + (t : ℂ)‖ ∧ 0 < ‖a + (t : ℂ)‖ := by
  have ht0 : 0 < t := by linarith [(norm_nonneg a).trans ha]
  have hdiff : |‖a + (t : ℂ)‖ - t| ≤ R := by
    have h := abs_norm_sub_norm_le (a + (t : ℂ)) (t : ℂ)
    rw [add_sub_cancel_right, norm_real, Real.norm_of_nonneg ht0.le] at h
    exact h.trans ha
  have hlow : t / 2 ≤ ‖a + (t : ℂ)‖ := by linarith [(abs_le.mp hdiff).1]
  have hz0 : 0 < ‖a + (t : ℂ)‖ := by linarith
  have hsqrt : t / 2 ≤ √(t * ‖a + (t : ℂ)‖) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hlow ht0.le]
  refine ⟨(Real.abs_log_sub_log_le_abs_sub_div_sqrt_mul ht0 hz0).trans ?_, hlow, hz0⟩
  calc |‖a + (t : ℂ)‖ - t| / √(t * ‖a + (t : ℂ)‖) ≤ R / (t / 2) := by
        exact div_le_div₀ ((norm_nonneg a).trans ha) hdiff (by positivity) hsqrt
    _ = 2 * R / t := by rw [div_div_eq_mul_div, mul_comm R]

private lemma abs_log_norm_Gamma_sub_le {R : ℝ} {a : ℂ} {t : ℝ}
    (ha : ‖a‖ ≤ R) (ht : 2 * R + 2 ≤ t) :
    |Real.log ‖Gamma (a + t)‖ - (t * Real.log t - t + (a.re - 1 / 2) * Real.log t)| ≤
      2 * R + 2 * R * (R + 1 / 2) + R * π + R + |Real.log (2 * π) / 2| + 1 := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  let z : ℂ := a + t
  obtain ⟨hlog, hlow, hzpos⟩ := abs_log_norm_sub_le ha ht
  have ht1 : 1 ≤ t := by linarith
  have hare : |a.re| ≤ R := (abs_re_le_norm a).trans ha
  have haim : |a.im| ≤ R := (abs_im_le_norm a).trans ha
  have hre : 0 < z.re := by
    simp only [z, add_re, ofReal_re]
    linarith [(abs_le.mp hare).1]
  have hsector : |z.arg| ≤ π - π / 2 := by
    rw [show π - π / 2 = π / 2 by ring]
    exact abs_arg_le_pi_div_two_iff.mpr hre.le
  let L := t * Real.log t - t + (a.re - 1 / 2) * Real.log t
  let S := (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * π) / 2
  have hdiff : S - L =
      (z.re - 1 / 2) * (Real.log ‖z‖ - Real.log t) - a.im * z.arg - a.re +
        Real.log (2 * π) / 2 := by
    simp only [S, L, z, add_re, add_im, ofReal_re, ofReal_im, add_zero]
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
    exact mul_le_mul haim (abs_arg_le_pi z) (abs_nonneg _) hR
  have hS : |Real.log ‖Gamma z‖ - S| ≤ 1 := by
    refine (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (half_pos Real.pi_pos)
      hsector (norm_pos_iff.mp hzpos)).le.trans ?_
    have hsin : Real.sin (π / 2 / 2) ^ 2 = 1 / 2 := by
      rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [hsin]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hmain : |S - L| ≤ 2 * R + 2 * R * (R + 1 / 2) + R * π + R +
      |Real.log (2 * π) / 2| := by
    rw [hdiff]
    grw [abs_add_le, abs_sub, abs_sub, hb1, hb2, hare]
  calc |Real.log ‖Gamma z‖ - L| ≤ |Real.log ‖Gamma z‖ - S| + |S - L| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

private lemma exists_uniform_stirling (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * R + 2 ≤ t →
      ‖Gamma (a + t)‖ ≤
          C * Real.exp (t * Real.log t - t + (a.re - 1 / 2) * Real.log t) ∧
      ‖(Gamma (a + t))⁻¹‖ ≤
          C * Real.exp (-(t * Real.log t - t + (a.re - 1 / 2) * Real.log t)) := by
  let D := 2 * R + 2 * R * (R + 1 / 2) + R * π + R + |Real.log (2 * π) / 2| + 1
  refine ⟨Real.exp D, (Real.exp_pos _).le, ?_⟩
  intro a ha t ht
  let L := t * Real.log t - t + (a.re - 1 / 2) * Real.log t
  have hlog : |Real.log ‖Gamma (a + t)‖ - L| ≤ D :=
    abs_log_norm_Gamma_sub_le ha ht
  dsimp only [L] at hlog
  have hre : 0 < (a + t).re := by
    simp only [add_re, ofReal_re]
    linarith [(abs_le.mp ((abs_re_le_norm a).trans ha)).1, (norm_nonneg a).trans ha]
  have hΓ := Real.exp_log (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hre))
  constructor
  · rw [← hΓ, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hlog).2])
  · rw [norm_inv, ← hΓ, ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hlog).1])

/-- Uniform reflected Stirling bound for shifts of norm at most `R` and
`2 * (R + 1) + 2 ≤ t`. -/
theorem exists_norm_inv_Gamma_sub_ofReal_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * (R + 1) + 2 ≤ t →
      ‖(Gamma (a - t))⁻¹‖ ≤
          C * Real.exp (t * Real.log t - t + (1 / 2 - a.re) * Real.log t) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_stirling (R + 1)
  let E := Real.exp (π * R)
  refine ⟨C * E, by positivity, ?_⟩
  intro a ha t ht
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  have hna : ‖1 - a‖ ≤ R + 1 := by
    calc ‖1 - a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ R + 1 := by rw [norm_one, add_comm 1]; gcongr
  have hre : 0 < (1 - a + t).re := by
    have := (abs_le.mp ((abs_re_le_norm a).trans ha)).2
    simp only [add_re, sub_re, one_re, ofReal_re]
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
  rw [show (1 - a).re - 1 / 2 = 1 / 2 - a.re by rw [sub_re, one_re]; ring] at hgb
  calc ‖sin (π * (a - t))‖ / ‖(π : ℂ)‖ * ‖Gamma (1 - a + t)‖
      ≤ E * (C * Real.exp (t * Real.log t - t + (1 / 2 - a.re) * Real.log t)) := by
        gcongr
    _ = C * E * Real.exp (t * Real.log t - t + (1 / 2 - a.re) * Real.log t) := by ring

/-- Stirling's upper bound for `Γ(a + t)`, uniformly when `‖a‖ ≤ R` and `2R + 2 ≤ t`. -/
theorem exists_norm_Gamma_add_ofReal_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * R + 2 ≤ t →
      ‖Gamma (a + t)‖ ≤
        C * Real.exp (t * Real.log t - t + (a.re - 1 / 2) * Real.log t) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_stirling R
  exact ⟨C, hC, fun a ha t ht ↦ (h a ha t ht).1⟩

/-- Stirling's upper bound for `1 / Γ(a + t)`, uniformly when `‖a‖ ≤ R` and
`2R + 2 ≤ t`. -/
theorem exists_norm_inv_Gamma_add_ofReal_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R → ∀ t : ℝ, 2 * R + 2 ≤ t →
      ‖(Gamma (a + t))⁻¹‖ ≤
        C * Real.exp (-(t * Real.log t - t + (a.re - 1 / 2) * Real.log t)) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_stirling R
  exact ⟨C, hC, fun a ha t ht ↦ (h a ha t ht).2⟩

private lemma exists_uniform_pair (R : ℝ) :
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
    have ht0 : 0 < t := by linarith [(norm_nonneg a).trans ha]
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

/-- Uniform polynomial bound `C |t|^(1 - Re (a + c))` for `2(R+1)+2 ≤ |t|`,
uniformly for `‖a‖, ‖c‖ ≤ R`. -/
theorem exists_norm_inv_Gamma_add_mul_inv_Gamma_sub_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a c : ℂ, ‖a‖ ≤ R → ‖c‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 ≤ |t| →
        ‖(Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹‖ ≤ C * |t| ^ (1 - (a + c).re) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_pair R
  refine ⟨C, hC, ?_⟩
  intro a c ha hc t ht
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    simpa [abs_of_nonneg h0] using (hb a c ha hc t ht).1
  · rw [abs_of_neg h0] at ht ⊢
    have := (hb a c ha hc (-t) ht).2
    simpa [abs_of_neg h0] using this

end Complex
