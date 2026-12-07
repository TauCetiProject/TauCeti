/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Convex.HermiteHadamard
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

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

private theorem sum_spacing_mul_inv_sin_sq_le_integral {ι : Type*} (s : Finset ι)
    {z r : ι → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < π) (hab : a ≤ b)
    (hends : ∀ j ∈ s, a ≤ z j - r j / 2 ∧ z j + r j / 2 ≤ b)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → r j ≤ |z j - z k|) :
    ∑ j ∈ s, r j * (sin (z j) ^ 2)⁻¹ ≤ ∫ t in a..b, (sin t ^ 2)⁻¹ := by
  let l j := z j - r j / 2
  let u j := z j + r j / 2
  let f (t : ℝ) := (sin t ^ 2)⁻¹
  have hsub (j) (hj : j ∈ s) : Icc (l j) (u j) ⊆ Icc a b :=
    Icc_subset_Icc (hends j hj).1 (hends j hj).2
  have hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ Ioc (l j) (u j)) := by
    intro j hj k hk hjk
    have hjk' := hsep j hj k hk hjk
    have hkj' := hsep k hk j hj hjk.symm
    rcases le_total (z j) (z k) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hjk'
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hkj'
      exact Ioc_disjoint_Ioc_of_le (b := u j) (c := l k) (by dsimp only [u, l]; linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hjk'
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hkj'
      exact (Ioc_disjoint_Ioc_of_le (b := u k) (c := l j) (by dsimp only [u, l]; linarith)).symm
  have hdom : Icc a b ⊆ Ioo 0 π := fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hc : ContinuousOn f (Icc a b) :=
    (continuous_sin.pow 2).continuousOn.inv₀ fun t ht ↦ pow_ne_zero _
      (sin_pos_of_pos_of_lt_pi (hdom ht).1 (hdom ht).2).ne'
  have hint : IntegrableOn f (Ioc a b) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcover : (⋃ j ∈ s, Ioc (l j) (u j)) ⊆ Ioc a b := by
    intro t ht
    obtain ⟨j, hj, hjt⟩ := Set.mem_iUnion₂.mp ht
    exact ⟨(hends j hj).1.trans_lt hjt.1, hjt.2.trans (hends j hj).2⟩
  rw [integral_of_le hab]
  calc
    _ ≤ ∑ j ∈ s, ∫ t in Ioc (l j) (u j), f t := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hw : u j - l j = r j := by dsimp only [u, l]; ring
      rcases lt_or_ge (l j) (u j) with hlu | hlu
      · have hconv := convexOn_inv_sin_sq_Ioo.subset ((hsub j hj).trans hdom) (convex_Icc _ _)
        have hm := (hermite_hadamard hlu hconv).1
        rw [le_inv_mul_iff₀ (sub_pos.mpr hlu), integral_of_le hlu.le] at hm
        have hz : (l j + u j) / 2 = z j := by dsimp only [u, l]; ring
        simpa only [hw, hz] using hm
      · rw [Ioc_eq_empty (not_lt.mpr hlu), setIntegral_empty]
        exact mul_nonpos_of_nonpos_of_nonneg (hw ▸ sub_nonpos.mpr hlu) (by positivity)
    _ = ∫ t in ⋃ j ∈ s, Ioc (l j) (u j), f t :=
      (integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioc) hdisj fun j hj ↦
        hint.mono_set (fun _ ht ↦ hcover (Set.mem_iUnion₂.mpr ⟨j, hj, ht⟩))).symm
    _ ≤ _ := setIntegral_mono_set hint (.of_forall fun t ↦ inv_nonneg.mpr (sq_nonneg (sin t)))
      (.of_forall fun _ hx ↦ hcover hx)

private theorem integral_inv_sin_sq_pi_mul_spacing_le {d : ℝ} (hd : 0 < d) :
    (∫ t in π * d / 2..π - π * d / 2, (sin t ^ 2)⁻¹) ≤ 4 / (π * d) := by
  by_cases hd₁ : d < 1
  swap
  · have hrev : π - π * d / 2 ≤ π * d / 2 := by
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt hd₁) pi_pos.le, mul_one π]
    rw [integral_symm]
    exact (neg_nonpos.mpr (integral_nonneg hrev fun _ _ ↦ by positivity)).trans (by positivity)
  let a := π * d / 2
  have ha : 0 < a := by positivity
  have haπ : a < π / 2 := by
    dsimp only [a]
    linarith [mul_lt_mul_of_pos_left hd₁ pi_pos]
  have hsub : uIcc a (π - a) ⊆ Ioo 0 π := by
    rw [uIcc_of_le (by linarith : a ≤ π - a)]
    exact fun _ h ↦ ⟨ha.trans_le h.1, h.2.trans_lt (by linarith)⟩
  rw [integral_inv_sin_sq (fun t ht ↦ (sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2).ne')]
  simp only [cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div, sub_neg_eq_add]
  have hcot : cos a / sin a ≤ a⁻¹ := by
    rw [← inv_div, ← tan_eq_sin_div_cos]
    exact inv_anti₀ ha (lt_tan ha haπ).le
  calc
    _ ≤ a⁻¹ + a⁻¹ := add_le_add hcot hcot
    _ = _ := by dsimp only [a]; ring

-- Taking fractional parts around the reference point cuts the circle at a pole.
-- The half-spacing intervals then stay within the symmetric cutoff and are separated.
private theorem halfSpacing_intervals_fract {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} (hi : i ∈ s)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    let z j := π * Int.fract (x j - x i)
    let r j := π * δ j
    (∀ j ∈ s.erase i, π * δ i / 2 ≤ z j - r j / 2 ∧ z j + r j / 2 ≤ π - π * δ i / 2) ∧
      (∀ j ∈ s.erase i, ∀ k ∈ s.erase i, j ≠ k → r j ≤ |z j - z k|) := by
  let y j := Int.fract (x j - x i)
  have hy (j) : ((y j : ℝ) : UnitAddCircle) = ((x j - x i : ℝ) : UnitAddCircle) :=
    AddCircle.coe_fract _
  dsimp only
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
      exact QuotientAddGroup.norm_mk_le_norm
    simpa only [← mul_sub, abs_mul, abs_of_pos pi_pos] using mul_le_mul_of_nonneg_left
      ((hsep j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hne).trans hdist)
      pi_pos.le

private theorem sin_sq_pi_mul_fract (t : ℝ) : sin (π * Int.fract t) ^ 2 = sin (π * t) ^ 2 := by
  have h : π * Int.fract t = π * t + ((-⌊t⌋ : ℤ) : ℝ) * π := by
    rw [← Int.self_sub_floor]
    push_cast
    ring
  have hsq := congrArg (fun u : ℝ ↦ u ^ 2) (abs_sin_add_int_mul_pi (π * t) (-⌊t⌋))
  simpa only [h, sq_abs] using hsq

/-- The squared cosecant row at `i`, with varying spacing weights `δ j`, is at most
`4 / (π² * δ i)`. Each `δ j` is a lower bound for all circular distances from `x j` to the
other points. Only the reference spacing must be positive; negative weights contribute
nonpositively and need not be excluded. -/
theorem sum_spacing_div_sin_sq_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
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
  -- Compare the scaled row with the integral between the two outer cutoffs.
  obtain ⟨hends, hsep'⟩ := halfSpacing_intervals_fract hi hsep
  have hmain := sum_spacing_mul_inv_sin_sq_le_integral (s.erase i)
    (by positivity : 0 < π * δ i / 2) (sub_lt_self π (by positivity : 0 < π * δ i / 2))
    (by linarith [mul_lt_mul_of_pos_left hd pi_pos]) hends hsep'
  simp_rw [sin_sq_pi_mul_fract, mul_assoc, ← div_eq_mul_inv, ← Finset.mul_sum] at hmain
  exact (mul_le_mul_iff_right₀ pi_pos).mp <|
    (hmain.trans (integral_inv_sin_sq_pi_mul_spacing_le hδi)).trans_eq (by
      field_simp [pi_pos.ne', hδi.ne'])

end TauCeti
