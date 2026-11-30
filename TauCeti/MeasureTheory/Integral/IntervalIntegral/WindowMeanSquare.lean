/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Mean-square bounds on a window

A family of primitives with a mean-square bound at the left endpoint and an almost-everywhere
mean-square bound on its integrands admits a bound at independently chosen points of the window.
This controls the number of indices for which a smoothed sum exceeds a given power somewhere on
the window, without discretizing the possible points of exceedance.
-/

public section

open Finset MeasureTheory Real Set
open scoped Interval

namespace TauCeti

/-- The squared increment of a primitive, divided by `y ^ (1 + r)`, is bounded by the integral
of the squared norm of its integrand with weight `t ^ (-r)`. -/
theorem norm_intervalIntegral_sq_div_rpow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {Y y r : ℝ} (hY : 0 < Y) (hy : Y ≤ y) (hr : 0 ≤ r)
    (hg : IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2) volume Y y) :
    ‖∫ t in Y..y, g t‖ ^ 2 / y ^ (1 + r) ≤ ∫ t in Y..y, t ^ (-r) * ‖g t‖ ^ 2 := by
  have hy₀ := hY.trans_le hy
  have hcs := sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (μ := volume) (fun t ↦ ‖g t‖) (Ioc Y y) measure_Ioc_lt_top.ne hg.1
  rw [Real.volume_real_Ioc_of_le hy, ← intervalIntegral.integral_of_le hy,
    ← intervalIntegral.integral_of_le hy] at hcs
  have hnonneg : 0 ≤ ∫ t in Y..y, ‖g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hy fun _ _ ↦ sq_nonneg _
  have htri := intervalIntegral.norm_integral_le_integral_norm (f := g) (μ := volume) hy
  have hnorm : ‖∫ t in Y..y, g t‖ ^ 2 ≤ y * ∫ t in Y..y, ‖g t‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right (by linarith) hnonneg))
  have hweight : ContinuousOn (fun t : ℝ ↦ t ^ (-r)) [[Y, y]] := by
    rw [uIcc_of_le hy]
    exact continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hY.trans_le ht.1).ne'
  calc
    _ ≤ (y * ∫ t in Y..y, ‖g t‖ ^ 2) / y ^ (1 + r) :=
      div_le_div_of_nonneg_right hnorm (rpow_nonneg hy₀.le _)
    _ = ∫ t in Y..y, y ^ (-r) * ‖g t‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, rpow_add hy₀, rpow_one, rpow_neg hy₀.le]
      field_simp
    _ ≤ _ := intervalIntegral.integral_mono_on hy (hg.const_mul _)
      (hg.continuousOn_mul hweight) fun t ht ↦
        mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_nonpos (hY.trans_le ht.1) ht.2 (neg_nonpos.mpr hr)) (sq_nonneg _)

/-- The normalized squared norms of independently sampled primitives are controlled by the
initial squared norms and the integral of the sum of the weighted squared integrands. -/
theorem sum_norm_sq_div_rpow_le_of_eq_add_intervalIntegral {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Finset ι} {f g : ι → ℝ → E} {Y X r : ℝ} {y : ι → ℝ}
    (hY : 0 < Y) (hr : 0 ≤ r) (hy : ∀ i ∈ S, y i ∈ Icc Y X)
    (hg : ∀ i ∈ S, IntervalIntegrable (fun t ↦ ‖g i t‖ ^ 2) volume Y X)
    (hf : ∀ i ∈ S, f i (y i) = f i Y + ∫ t in Y..y i, g i t) :
    ∑ i ∈ S, ‖f i (y i)‖ ^ 2 / (y i) ^ (1 + r) ≤
      2 * ((∑ i ∈ S, ‖f i Y‖ ^ 2) / Y ^ (1 + r)) +
        2 * ∫ t in Y..X, ∑ i ∈ S, t ^ (-r) * ‖g i t‖ ^ 2 := by
  obtain rfl | ⟨j, hj⟩ := S.eq_empty_or_nonempty
  · simp
  have hYX := (hy j hj).1.trans (hy j hj).2
  have hw : ContinuousOn (fun t : ℝ ↦ t ^ (-r)) [[Y, X]] := by
    rw [uIcc_of_le hYX]
    exact continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hY.trans_le ht.1).ne'
  have hwi (i) (hi : i ∈ S) := (hg i hi).continuousOn_mul hw
  calc
    _ ≤ ∑ i ∈ S, (2 * (‖f i Y‖ ^ 2 / Y ^ (1 + r)) +
        2 * ∫ t in Y..X, t ^ (-r) * ‖g i t‖ ^ 2) := by
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨hYi, hiX⟩ := hy i hi
      have hsub : [[Y, y i]] ⊆ [[Y, X]] := by
        rw [uIcc_of_le hYi, uIcc_of_le hYX]
        exact Icc_subset_Icc_right hiX
      have hinc := norm_intervalIntegral_sq_div_rpow_le hY hYi hr ((hg i hi).mono_set hsub)
      have hmono : (∫ t in Y..y i, t ^ (-r) * ‖g i t‖ ^ 2) ≤
          ∫ t in Y..X, t ^ (-r) * ‖g i t‖ ^ 2 := by
        refine intervalIntegral.integral_mono_interval le_rfl hYi hiX ?_ (hwi i hi)
        exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          mul_nonneg (rpow_nonneg (hY.trans ht.1).le _) (sq_nonneg _)
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i Y)
        (∫ t in Y..y i, g i t)) 2
      rw [hf i hi]
      refine (div_le_div_of_nonneg_right (htri.trans add_sq_le)
        (rpow_nonneg (hY.trans_le hYi).le _)).trans ?_
      rw [mul_div_assoc, add_div, ← mul_add]
      have hinitial := div_le_div_of_nonneg_left (sq_nonneg ‖f i Y‖)
        (rpow_pos_of_pos hY (1 + r)) (rpow_le_rpow hY.le hYi (by positivity : 0 ≤ 1 + r))
      exact mul_le_mul_of_nonneg_left (add_le_add hinitial (hinc.trans hmono)) (by norm_num)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, intervalIntegral.integral_finsetSum hwi]

/-- For `0 < s < r`, an integrand dominated by `A * (log t / t)` has integral against the weight
`t ^ (-r)` at most `A * Y ^ (s - r) / (s * (r - s))` on a positive interval starting at `Y`. -/
theorem intervalIntegral_rpow_mul_le_of_ae_le_log_div {F : ℝ → ℝ} {Y X A r s : ℝ}
    (hY : 0 < Y) (hYX : Y ≤ X) (hA : 0 ≤ A) (hs : 0 < s) (hsr : s < r)
    (h : ∀ᵐ t ∂volume.restrict (Ioc Y X), F t ≤ A * (log t / t)) :
    (∫ t in Y..X, t ^ (-r) * F t) ≤ A * Y ^ (s - r) / (s * (r - s)) := by
  have := sub_pos.mpr hsr
  rw [intervalIntegral.integral_of_le hYX]
  by_cases hi : IntegrableOn (fun t ↦ t ^ (-r) * F t) (Ioc Y X) volume
  swap
  · rw [integral_undef hi]
    positivity
  have htail : IntegrableOn (fun t : ℝ ↦ (A / s) * t ^ (s - r - 1)) (Ioi Y) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : s - r - 1 < -1) hY).const_mul _
  have hdom : ∀ᵐ t ∂volume.restrict (Ioc Y X),
      t ^ (-r) * F t ≤ (A / s) * t ^ (s - r - 1) := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht hmem
    have ht₀ := hY.trans hmem.1
    calc
      _ ≤ t ^ (-r) * (A * (log t / t)) :=
        mul_le_mul_of_nonneg_left ht (rpow_nonneg ht₀.le _)
      _ ≤ t ^ (-r) * (A * (t ^ s / s / t)) := by
        gcongr; exact log_le_rpow_div ht₀.le hs
      _ = _ := by
        have hr₀ := (rpow_pos_of_pos ht₀ r).ne'
        rw [rpow_sub ht₀, rpow_sub ht₀, rpow_one, rpow_neg ht₀.le]
        field_simp
  calc
    _ ≤ ∫ t in Ioc Y X, (A / s) * t ^ (s - r - 1) :=
      integral_mono_ae hi (htail.mono_set Ioc_subset_Ioi_self) hdom
    _ ≤ ∫ t in Ioi Y, (A / s) * t ^ (s - r - 1) :=
      setIntegral_mono_set htail
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
          have ht₀ := hY.trans ht
          positivity) (.of_forall Ioc_subset_Ioi_self)
    _ = _ := by
      have he : s - r - 1 + 1 = s - r := by ring
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hY, he,
        show s - r = -(r - s) by ring, div_neg, neg_div, neg_neg]
      field_simp

/-- Quantitative mean-square bound at independently chosen points `y i` of a window `[Y, X]`.
If each sampled value is the initial value plus the interval integral of an integrand up to
`y i`, then a mean-square bound `A * (Y * log Y)` on the initial values and an almost-everywhere
mean-square bound `A * (log t / t)` on the integrands control the normalized sum. No
measurability is assumed: an integrand that is not a.e. strongly measurable contributes a zero
integral. -/
theorem sum_norm_sq_div_rpow_le_of_mean_square {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Finset ι} {f g : ι → ℝ → E} {Y X A r s : ℝ} {y : ι → ℝ}
    (hY : 0 < Y) (hA : 0 ≤ A) (hs : 0 < s) (hsr : s < r) (hy : ∀ i ∈ S, y i ∈ Icc Y X)
    (hf : ∀ i ∈ S, f i (y i) = f i Y + ∫ t in Y..y i, g i t)
    (hstart : ∑ i ∈ S, ‖f i Y‖ ^ 2 ≤ A * (Y * log Y))
    (henergy : ∀ᵐ t ∂volume.restrict (Ioc Y X), ∑ i ∈ S, ‖g i t‖ ^ 2 ≤ A * (log t / t)) :
    ∑ i ∈ S, ‖f i (y i)‖ ^ 2 / (y i) ^ (1 + r) ≤
      (2 / s + 2 / (s * (r - s))) * A * Y ^ (s - r) := by
  classical
  have := sub_pos.mpr hsr
  obtain rfl | ⟨j, hj⟩ := S.eq_empty_or_nonempty
  · rw [sum_empty]
    positivity
  have hYX := (hy j hj).1.trans (hy j hj).2
  -- Truncate each integrand to `Ioc Y (y i)`, or to zero if it is not a.e. strongly measurable
  -- there. This keeps the integral up to `y i`, is measurable on the window, and only decreases
  -- norms.
  let g' : ι → ℝ → E := fun i ↦
    if AEStronglyMeasurable (g i) (volume.restrict (Ioc Y (y i))) then
      (Ioc Y (y i)).indicator (g i) else 0
  have hg'm (i : ι) : AEStronglyMeasurable (g' i) (volume.restrict (Ioc Y X)) := by
    by_cases hm : AEStronglyMeasurable (g i) (volume.restrict (Ioc Y (y i)))
    · simp only [g', hm, ↓reduceIte]
      exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hm).restrict
    · simp only [g', hm, ↓reduceIte]
      exact aestronglyMeasurable_const
  have hg'le (i : ι) (t : ℝ) : ‖g' i t‖ ≤ ‖g i t‖ := by
    by_cases hm : AEStronglyMeasurable (g i) (volume.restrict (Ioc Y (y i)))
    · simp only [g', hm, ↓reduceIte]
      exact norm_indicator_le_norm_self _ _
    · simp [g', hm]
  have hf' (i : ι) (hi : i ∈ S) : f i (y i) = f i Y + ∫ t in Y..y i, g' i t := by
    rw [hf i hi]
    congr 1
    have hYi := (hy i hi).1
    rw [intervalIntegral.integral_of_le hYi, intervalIntegral.integral_of_le hYi]
    by_cases hm : AEStronglyMeasurable (g i) (volume.restrict (Ioc Y (y i)))
    · simp only [g', hm, ↓reduceIte]
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_self]
    · simp only [g', hm, ↓reduceIte, Pi.zero_apply, integral_zero]
      exact integral_undef fun hint ↦ hm hint.aestronglyMeasurable
  have henergy' : ∀ᵐ t ∂volume.restrict (Ioc Y X),
      ∑ i ∈ S, ‖g' i t‖ ^ 2 ≤ A * (log t / t) :=
    henergy.mono fun t ht ↦ (sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hg'le i t) 2).trans ht
  have hne (t : ℝ) (ht : t ∈ Icc Y X) : t ≠ 0 := (hY.trans_le ht.1).ne'
  have hlog : ContinuousOn log (Icc Y X) := continuousOn_log.mono fun t ht ↦ hne t ht
  have hb : ContinuousOn (fun t : ℝ ↦ A * (log t / t)) (Icc Y X) :=
    continuousOn_const.mul (hlog.div continuousOn_id hne)
  have hsq (i : ι) (hi : i ∈ S) : IntervalIntegrable (fun t ↦ ‖g' i t‖ ^ 2) volume Y X := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hYX]
    refine (hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
      ((hg'm i).norm.pow 2) (henergy'.mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (single_le_sum (fun j _ ↦ sq_nonneg ‖g' j t‖) hi).trans ht
  have hinit : (∑ i ∈ S, ‖f i Y‖ ^ 2) / Y ^ (1 + r) ≤ A * Y ^ (s - r) / s := by
    refine (div_le_div_of_nonneg_right hstart (rpow_nonneg hY.le _)).trans ?_
    calc
      _ ≤ A * (Y * (Y ^ s / s)) / Y ^ (1 + r) := by
        gcongr; exact log_le_rpow_div hY.le hs
      _ = _ := by
        have hr₀ := (rpow_pos_of_pos hY r).ne'
        rw [rpow_add hY, rpow_one, rpow_sub hY]
        field_simp
  have hsum : (∫ t in Y..X, ∑ i ∈ S, t ^ (-r) * ‖g' i t‖ ^ 2) ≤
      A * Y ^ (s - r) / (s * (r - s)) := by
    simp only [← mul_sum]
    exact intervalIntegral_rpow_mul_le_of_ae_le_log_div hY hYX hA hs hsr henergy'
  refine (sum_norm_sq_div_rpow_le_of_eq_add_intervalIntegral hY (by linarith) hy hsq hf').trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hinit (by norm_num))
    (mul_le_mul_of_nonneg_left hsum (by norm_num))).trans_eq (by ring)

/-- Count indices of a family of primitives whose norm reaches `c * y ^ (1 / 2 + τ)` somewhere
on `[Y, X]`. With initial and integrand mean-square bounds of size `A`, there are at most
`(2 / τ + 2 / τ ^ 2) * A * Y ^ (-τ) / c ^ 2` such indices. -/
theorem card_filter_exists_mul_rpow_le_norm_le_of_mean_square {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Finset ι} {f g : ι → ℝ → E} {Y X A τ c : ℝ}
    (hY : 0 < Y) (hA : 0 ≤ A) (hτ : 0 < τ) (hc : 0 < c)
    (hf : ∀ i ∈ S, ∀ y ∈ Icc Y X, f i y = f i Y + ∫ t in Y..y, g i t)
    (hstart : ∑ i ∈ S, ‖f i Y‖ ^ 2 ≤ A * (Y * log Y))
    (henergy : ∀ᵐ t ∂volume.restrict (Ioc Y X), ∑ i ∈ S, ‖g i t‖ ^ 2 ≤ A * (log t / t)) :
    haveI := Classical.propDecidable
    ((S.filter fun i ↦ ∃ y ∈ Icc Y X, c * y ^ ((1 : ℝ) / 2 + τ) ≤ ‖f i y‖).card : ℝ) ≤
      (2 / τ + 2 / τ ^ 2) * A * Y ^ (-τ) / c ^ 2 := by
  classical
  by_cases hYX : Y ≤ X
  swap
  · have hzero : 0 ≤ (2 / τ + 2 / τ ^ 2) * A * Y ^ (-τ) / c ^ 2 := by positivity
    simpa [Set.Icc_eq_empty hYX] using hzero
  let B := S.filter fun i ↦ ∃ y ∈ Icc Y X, c * y ^ ((1 : ℝ) / 2 + τ) ≤ ‖f i y‖
  have hs (i : ι) : ∃ y ∈ Icc Y X, i ∈ B → c * y ^ ((1 : ℝ) / 2 + τ) ≤ ‖f i y‖ := by
    by_cases hi : i ∈ B
    · obtain ⟨z, hz, hle⟩ := (mem_filter.mp hi).2
      exact ⟨z, hz, fun _ ↦ hle⟩
    · exact ⟨Y, ⟨le_rfl, hYX⟩, fun h ↦ (hi h).elim⟩
  choose y hy hle using hs
  have hsample := sum_norm_sq_div_rpow_le_of_mean_square (r := 2 * τ) (s := τ) hY hA hτ
    (by linarith) (fun i _ ↦ hy i) (fun i hi ↦ hf i hi (y i) (hy i)) hstart henergy
  rw [show τ * (2 * τ - τ) = τ ^ 2 by ring, show τ - 2 * τ = -τ by ring] at hsample
  have hcount : (B.card : ℝ) * c ^ 2 ≤ ∑ i ∈ S, ‖f i (y i)‖ ^ 2 / (y i) ^ (1 + 2 * τ) := calc
    _ = ∑ _i ∈ B, c ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ B, ‖f i (y i)‖ ^ 2 / (y i) ^ (1 + 2 * τ) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hi₀ := hY.trans_le (hy i).1
      rw [le_div_iff₀ (rpow_pos_of_pos hi₀ _)]
      have hb := pow_le_pow_left₀ (by positivity : 0 ≤ c * y i ^ ((1 : ℝ) / 2 + τ)) (hle i hi) 2
      have he : (1 / 2 + τ) * (2 : ℝ) = 1 + 2 * τ := by ring
      rwa [mul_pow, ← rpow_two (x := y i ^ (1 / 2 + τ)), ← rpow_mul hi₀.le, he] at hb
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦
      div_nonneg (sq_nonneg _) (rpow_nonneg (hY.trans_le (hy i).1).le _)
  calc
    _ = (B.card : ℝ) := rfl
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      exact hcount.trans hsample

/-- Count indices of a family of primitives whose norm exceeds `c * y ^ (1 / 2 + τ)` somewhere
on `[Y, X]`. With initial and integrand mean-square bounds of size `A`, there are at most
`(2 / τ + 2 / τ ^ 2) * A * Y ^ (-τ) / c ^ 2` such indices. -/
theorem card_filter_exists_norm_gt_le_of_mean_square {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Finset ι} {f g : ι → ℝ → E} {Y X A τ c : ℝ}
    (hY : 0 < Y) (hA : 0 ≤ A) (hτ : 0 < τ) (hc : 0 < c)
    (hf : ∀ i ∈ S, ∀ y ∈ Icc Y X, f i y = f i Y + ∫ t in Y..y, g i t)
    (hstart : ∑ i ∈ S, ‖f i Y‖ ^ 2 ≤ A * (Y * log Y))
    (henergy : ∀ᵐ t ∂volume.restrict (Ioc Y X), ∑ i ∈ S, ‖g i t‖ ^ 2 ≤ A * (log t / t)) :
    haveI := Classical.propDecidable
    ((S.filter fun i ↦ ∃ y ∈ Icc Y X, c * y ^ ((1 : ℝ) / 2 + τ) < ‖f i y‖).card : ℝ) ≤
      (2 / τ + 2 / τ ^ 2) * A * Y ^ (-τ) / c ^ 2 := by
  classical
  refine le_trans ?_
    (card_filter_exists_mul_rpow_le_norm_le_of_mean_square hY hA hτ hc hf hstart henergy)
  refine Nat.cast_le.mpr (card_le_card (monotone_filter_right S fun i _ h ↦ ?_))
  obtain ⟨y, hy, hlt⟩ := h
  exact ⟨y, hy, hlt.le⟩

end TauCeti
