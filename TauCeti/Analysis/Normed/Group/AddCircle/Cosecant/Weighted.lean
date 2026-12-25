/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Convex.HermiteHadamard
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds

/-!
# Weighted cosecant row bound

A square-cosecant row sum with individual spacing weights is bounded by the reciprocal
of the spacing at the reference point. Unlike a uniform-separation estimate, this retains
the different spacings of the entries. This is the diagonal estimate in the weighted finite
Hilbert inequality: Montgomery and Vaughan, *Hilbert's inequality*, J. London Math. Soc.
(2) 8 (1974), 73–82, Lemma 2.
-/

public section

open Real Set MeasureTheory intervalIntegral

namespace TauCeti

-- Taking fractional parts around the reference point cuts the circle at a pole.
-- The half-spacing intervals then stay within the symmetric cutoff and are separated.
private theorem halfSpacing_intervals_fract {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} (hi : i ∈ s)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    (∀ j ∈ s.erase i, π * δ i / 2 ≤ π * Int.fract (x j - x i) - π * δ j / 2 ∧
      π * Int.fract (x j - x i) + π * δ j / 2 ≤ π - π * δ i / 2) ∧
    (∀ j ∈ s.erase i, ∀ k ∈ s.erase i, j ≠ k →
      π * δ j ≤ |π * Int.fract (x j - x i) - π * Int.fract (x k - x i)|) := by
  let y j := Int.fract (x j - x i)
  have hy (j) : ((y j : ℝ) : UnitAddCircle) = ((x j - x i : ℝ) : UnitAddCircle) :=
    AddCircle.coe_fract _
  constructor
  · intro j hj
    have hji := Finset.ne_of_mem_erase hj
    have hjs := Finset.mem_of_mem_erase hj
    have hnorm : max (δ i) (δ j) ≤ ‖((x j - x i : ℝ) : UnitAddCircle)‖ := by
      refine max_le ?_ (hsep j hjs i hi hji)
      simpa only [AddCircle.coe_sub, norm_sub_rev] using hsep i hi j hjs hji.symm
    rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min] at hnorm
    obtain ⟨hl, hu⟩ := le_min_iff.mp hnorm
    have hlo := mul_le_mul_of_nonneg_left hl pi_pos.le
    have hup := mul_le_mul_of_nonneg_left hu pi_pos.le
    rw [mul_sub, mul_one] at hup
    have hd := mul_le_mul_of_nonneg_left (le_max_left (δ i) (δ j)) pi_pos.le
    have hr := mul_le_mul_of_nonneg_left (le_max_right (δ i) (δ j)) pi_pos.le
    exact ⟨by linarith only [hlo, hd, hr], by linarith only [hup, hd, hr]⟩
  · intro j hj k hk hne
    have hcomp : ((y j - y k : ℝ) : UnitAddCircle) = ((x j - x k : ℝ) : UnitAddCircle) := by
      simp only [AddCircle.coe_sub, hy, sub_sub_sub_cancel_right]
    have hdist : ‖((x j - x k : ℝ) : UnitAddCircle)‖ ≤ |y j - y k| := by
      rw [← hcomp, ← Real.norm_eq_abs]
      -- The unit circle is the normed quotient of ℝ by the integer multiples of 1.
      exact QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
    simpa only [← mul_sub, abs_mul, abs_of_pos pi_pos] using mul_le_mul_of_nonneg_left
      ((hsep j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hne).trans hdist)
      pi_pos.le

/-- The sum of squared cosecants over `s.erase i` with weights `δ j` is at most
`4 / (π² * δ i)`. Each `δ j` is a lower bound for all circular distances from `x j` to the
other points. Only the reference spacing must be positive; negative weights contribute
nonpositively and need not be excluded. This is the diagonal estimate from Montgomery and
Vaughan, *Hilbert's inequality* (1974), Lemma 2. -/
theorem sum_erase_div_sin_sq_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} (hi : i ∈ s) (hδi : 0 < δ i)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    ∑ j ∈ s.erase i, δ j / sin (π * (x j - x i)) ^ 2 ≤ 4 / (π ^ 2 * δ i) := by
  rcases (s.erase i).eq_empty_or_nonempty with hempty | ⟨k, hk⟩
  · rw [hempty, Finset.sum_empty]
    positivity
  have hd : δ i < 1 :=
    (hsep i hi k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm).trans_lt <|
      (AddCircle.norm_le_half_period 1 (x := ((x i - x k : ℝ) : UnitAddCircle))
        one_ne_zero).trans_lt (by norm_num)
  let a := π * δ i / 2
  have ha : 0 < a := by positivity
  have haπ : a < π / 2 := by
    dsimp only [a]
    linarith [mul_lt_mul_of_pos_left hd pi_pos]
  have hab : a ≤ π - a := by linarith
  -- Compare the scaled row with the integral between the two outer cutoffs.
  obtain ⟨hends, hsep'⟩ := halfSpacing_intervals_fract hi hsep
  have hdom : Icc a (π - a) ⊆ Ioo 0 π := Icc_subset_Ioo ha (sub_lt_self π ha)
  have hconv := convexOn_inv_sin_sq_Ioo.subset hdom (convex_Icc _ _)
  have hnonneg (t : ℝ) : 0 ≤ (sin t ^ 2)⁻¹ := by positivity
  have hmain := hconv.sum_mul_le_intervalIntegral_midpoint hab
    (fun t _ ↦ hnonneg t) (fun j _ _ ↦ hnonneg _) hends hsep'
  have hper : Function.Periodic (fun t ↦ sin (π * t) ^ 2) 1 :=
    fun t ↦ by simp only [mul_add, mul_one, sin_add_pi, neg_sq]
  simp_rw [hper.apply_fract, mul_assoc, ← div_eq_mul_inv, ← Finset.mul_sum] at hmain
  -- The ordered cutoffs lie between the poles, so the integral is bounded by `2 / a`.
  have hcut : (∫ t in a..π - a, (sin t ^ 2)⁻¹) ≤ 4 / (π * δ i) := by
    have hsub : uIcc a (π - a) ⊆ Ioo 0 π := by
      rwa [uIcc_of_le hab]
    rw [integral_inv_sin_sq (fun t ht ↦ (sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2).ne')]
    have hreflect : cot (π - a) = -cot a := by
      simp only [← tan_inv_eq_cot, tan_pi_sub, inv_neg]
    rw [hreflect, sub_neg_eq_add]
    have hcot : cot a ≤ a⁻¹ := (cot_lt_inv ha (by linarith [pi_pos])).le
    calc
      _ ≤ a⁻¹ + a⁻¹ := add_le_add hcot hcot
      _ = _ := by dsimp only [a]; ring
  exact (mul_le_mul_iff_right₀ pi_pos).mp <|
    (hmain.trans hcut).trans_eq (by field_simp [pi_pos.ne', hδi.ne'])

end TauCeti
