/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed squared-cosecant integral

We bound the integral of a product of two squared cosecants over the two arcs left after
cutting out neighborhoods of their poles. This is the integral majorant used for the mixed
row sum in the weighted Hilbert inequality. The bound is that of Montgomery and Vaughan,
*Hilbert's inequality*, J. London Math. Soc. (2) **8** (1974), 73–82, Lemma 5. We use a
real antiderivative: the cotangent and logarithmic corrections at the cut endpoints both
have nonpositive sign.
-/

public section

open Real Set

namespace TauCeti

private noncomputable def mixedPrimitive (a x : ℝ) : ℝ :=
  (-cot x - cot (x - a) + 2 * cot a * (log (sin x) - log (sin (x - a)))) / sin a ^ 2

private theorem hasDerivAt_mixedPrimitive {a x : ℝ}
    (ha : sin a ≠ 0) (hx : sin x ≠ 0) (hxa : sin (x - a) ≠ 0) :
    HasDerivAt (mixedPrimitive a) ((sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) x := by
  have hcot (y : ℝ) (hy : sin y ≠ 0) : HasDerivAt cot (-(sin y ^ 2)⁻¹) y := by
    rw [show cot = (fun t ↦ cos t / sin t) from funext cot_eq_cos_div_sin]
    refine ((hasDerivAt_cos y).div (hasDerivAt_sin y) hy).congr_deriv ?_
    rw [neg_mul, ← pow_two, ← pow_two, ← neg_add', sin_sq_add_cos_sq]
    simp [div_eq_mul_inv]
  have hsub := (hasDerivAt_id x).sub_const a
  have hs := ((hasDerivAt_sin (x - a)).comp x hsub)
  have ht := ((hcot (x - a) hxa).comp x hsub)
  simp only [id_eq, mul_one, Function.comp_def] at hs ht
  refine (((hcot x hx).neg.sub ht).add
    ((((hasDerivAt_sin x).log hx).sub (hs.log hxa)).const_mul (2 * cot a))).div_const
    (sin a ^ 2) |>.congr_deriv ?_
  simp only [neg_neg, ← cot_eq_cos_div_sin, ← div_eq_mul_inv]
  have hsq (y : ℝ) (hy : sin y ≠ 0) : (sin y ^ 2)⁻¹ = 1 + cot y ^ 2 := by
    rw [cot_eq_cos_div_sin]
    field_simp
    linarith [sin_sq_add_cos_sq y]
  -- The cotangent subtraction identity reduces the derivative to a polynomial identity.
  have hprod : cot x * cot (x - a) + 1 = cot a * (cot (x - a) - cot x) := by
    simp only [cot_eq_cos_div_sin]
    field_simp
    have hs' := sin_sub x (x - a)
    have hc' := cos_sub x (x - a)
    rw [sub_sub_cancel] at hs' hc'
    linear_combination - sin a * hc' + cos a * hs'
  simp only [div_eq_mul_inv, hsq a ha, hsq x hx, hsq (x - a) hxa]
  linear_combination (2 * cot a ^ 2 + 1 - cot x * cot (x - a) -
    cot a * (cot (x - a) - cot x)) * hprod

private theorem integral_mixed_eq_sub {a l u : ℝ} (ha : sin a ≠ 0)
    (h : ∀ x ∈ uIcc l u, sin x ≠ 0 ∧ sin (x - a) ≠ 0) :
    (∫ x in l..u, (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) =
      mixedPrimitive a u - mixedPrimitive a l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_mixedPrimitive ha (h x hx).1 (h x hx).2)
  exact ((continuous_sin.continuousOn.pow 2).inv₀ (fun x hx ↦ pow_ne_zero _ (h x hx).1) |>.mul
    (((continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn.pow 2).inv₀
      (fun x hx ↦ pow_ne_zero _ (h x hx).2))).intervalIntegrable

private theorem mixed_cut_correction_nonpos {a b : ℝ} (hb : 0 < b)
    (hba : b < a) (hab : a + b < π) :
    cot (a + b) - cot (a - b) +
      2 * cot a * (log (sin (a - b)) - log (sin (a + b))) ≤ 0 := by
  have hm := sin_pos_of_pos_of_lt_pi (show 0 < a - b by linarith) (by linarith)
  have hp := sin_pos_of_pos_of_lt_pi (show 0 < a + b by linarith) hab
  have ha := sin_pos_of_pos_of_lt_pi (hb.trans hba) (by linarith)
  have hcot : cot (a + b) ≤ cot (a - b) := by
    simp only [cot_eq_cos_div_sin]
    apply (div_le_div_iff₀ hp hm).2
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2 * b by positivity) (by linarith)
    rw [show 2 * b = (a + b) - (a - b) by ring, sin_sub] at hs
    linarith
  have hs : sin (a + b) - sin (a - b) = 2 * cos a * sin b := by
    rw [sin_add, sin_sub]
    ring
  have hb' : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hlog : 2 * cot a * (log (sin (a - b)) - log (sin (a + b))) ≤ 0 := by
    rw [cot_eq_cos_div_sin]
    by_cases hc : 0 ≤ cos a
    · have hsin : sin (a - b) ≤ sin (a + b) := by nlinarith [mul_nonneg hc hb'.le]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (log_le_log hm hsin))
    · have hcos : cos a ≤ 0 := le_of_not_ge hc
      have hsin : sin (a + b) ≤ sin (a - b) := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hcos hb'.le]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg hcos ha.le))
        (sub_nonneg.mpr (log_le_log hp hsin))
  linarith

private theorem mixed_cut_endpoints_le {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hba : b < a) (hca : c < a) (hab : a + b < π) (hac : a + c < π) :
    (mixedPrimitive a (a - c) - mixedPrimitive a b) +
      (mixedPrimitive a (π - b) - mixedPrimitive a (a + c)) ≤
      (2 * cot b + 2 * cot c) / sin a ^ 2 := by
  -- Pair the two endpoints of each cut, using reflection and periodicity at the first cut.
  have hb' := mixed_cut_correction_nonpos hb hba hab
  have hc' := mixed_cut_correction_nonpos hc hca hac
  have hcotneg (x : ℝ) : cot (-x) = -cot x := by simp [cot_eq_cos_div_sin, div_neg]
  have hcotpi (x : ℝ) : cot (π - x) = -cot x := by simp [cot_eq_cos_div_sin, neg_div]
  simp only [mixedPrimitive, sub_sub_cancel_left, hcotneg, hcotpi, sin_neg, sin_pi_sub,
    log_neg_eq_log, add_sub_cancel_left,
    show b - a = -(a - b) by ring, show π - b - a = π - (a + b) by ring]
  simp only [← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith

/-- The integral of the mixed squared-cosecant kernel over the two gaps between the cuts
of radii `b` and `c` about `0` and `a`, on a circle of circumference `π`. Each cut radius
is less than the distance between the poles. The integrals are oriented, so the estimate
also holds when the cuts overlap and a gap is reversed. -/
theorem integral_mul_inv_sin_sq_cut_le {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hba : b < min a (π - a)) (hca : c < min a (π - a)) :
    (∫ x in b..a - c, (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) +
      (∫ x in a + c..π - b, (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) ≤
      (2 * cot b + 2 * cot c) / sin a ^ 2 := by
  obtain ⟨hb1, hb2⟩ := lt_min_iff.mp hba
  obtain ⟨hc1, hc2⟩ := lt_min_iff.mp hca
  have ha := sin_pos_of_pos_of_lt_pi (show 0 < a by linarith) (by linarith)
  have h₁ : ∀ x ∈ uIcc b (a - c), sin x ≠ 0 ∧ sin (x - a) ≠ 0 := by
    intro x hx
    rcases mem_uIcc.mp hx with hx | hx <;>
      exact ⟨(sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne',
        (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne⟩
  have h₂ : ∀ x ∈ uIcc (a + c) (π - b), sin x ≠ 0 ∧ sin (x - a) ≠ 0 := by
    intro x hx
    rcases mem_uIcc.mp hx with hx | hx <;>
      exact ⟨(sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne',
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'⟩
  rw [integral_mixed_eq_sub ha.ne' h₁, integral_mixed_eq_sub ha.ne' h₂]
  exact mixed_cut_endpoints_le hb hc hb1 hc1 (by linarith) (by linarith)

/-- The mixed squared-cosecant integral on the unit circle, with angular cut radii
`π * b` and `π * c`. The right-hand side has inverse-linear dependence on each radius. -/
theorem integral_mul_inv_sin_sq_pi_mul_cut_le {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hba : b < min a (1 - a)) (hca : c < min a (1 - a)) :
    (∫ x in b..a - c, (sin (π * x) ^ 2)⁻¹ * (sin (π * (x - a)) ^ 2)⁻¹) +
      (∫ x in a + c..1 - b, (sin (π * x) ^ 2)⁻¹ * (sin (π * (x - a)) ^ 2)⁻¹) ≤
      (2 / (π ^ 2 * b) + 2 / (π ^ 2 * c)) / sin (π * a) ^ 2 := by
  have hscale {r : ℝ} (hr : r < min a (1 - a)) : π * r < min (π * a) (π - π * a) := by
    rw [lt_min_iff] at hr ⊢
    exact ⟨mul_lt_mul_of_pos_left hr.1 pi_pos,
      by simpa only [mul_sub, mul_one] using mul_lt_mul_of_pos_left hr.2 pi_pos⟩
  have hcot {r : ℝ} (hr : 0 < r) (hr' : r < min a (1 - a)) : cot (π * r) ≤ (π * r)⁻¹ := by
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hr'
    have hp : π * r < π / 2 := by
      linarith [mul_lt_mul_of_pos_left (show r < 1 / 2 by linarith) pi_pos]
    rw [cot_eq_cos_div_sin, ← inv_div, ← tan_eq_sin_div_cos]
    exact inv_anti₀ (by positivity) (le_tan (by positivity) hp)
  let f (x : ℝ) := (sin x ^ 2)⁻¹ * (sin (x - π * a) ^ 2)⁻¹
  have hsubst (l u : ℝ) :
      (∫ x in l..u, (sin (π * x) ^ 2)⁻¹ * (sin (π * (x - a)) ^ 2)⁻¹) =
        π⁻¹ * ∫ x in π * l..π * u, f x := by
    simpa only [f, mul_sub, smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_left (a := l) (b := u) f pi_ne_zero)
  rw [hsubst b (a - c), hsubst (a + c) (1 - b), ← mul_add,
    mul_sub π a c, mul_add π a c, mul_sub π 1 b, mul_one]
  dsimp only [f]
  calc
    _ ≤ π⁻¹ * ((2 * cot (π * b) + 2 * cot (π * c)) / sin (π * a) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (integral_mul_inv_sin_sq_cut_le (by positivity) (by positivity) (hscale hba) (hscale hca))
        (by positivity)
    _ ≤ π⁻¹ * ((2 * (π * b)⁻¹ + 2 * (π * c)⁻¹) / sin (π * a) ^ 2) := by
      gcongr
      · exact hcot hb hba
      · exact hcot hc hca
    _ = _ := by ring

end TauCeti
