/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Inequalities.Hilbert.Basic

/-!
# Hilbert's inequality for series with weights

Let `w` and `v` be sequences of weights with partial sums `Wₘ = w₀ + ⋯ + wₘ` and
`Vₙ = v₀ + ⋯ + vₙ`. For conjugate exponents `p` and `q` and nonnegative sequences `a`, `b`,

`∑ₘ ∑ₙ wₘ^(1/q) vₙ^(1/p) aₘ bₙ / (Wₘ + Vₙ) ≤ π / sin (π / p) ‖a‖_p ‖b‖_q`,

with strict inequality when `a` and `b` are nonzero and of finite norm. All quantities, the weights
included, are in `ℝ≥0∞`; no positivity or finiteness of the weights is needed. For `w = v = 1` the
denominator is `m + n + 2`.

## Main results

* `TauCeti.hilbert_tsum_weighted_le`: the inequality for all weights and all sequences;
* `TauCeti.hilbert_tsum_weighted_lt`: the strict inequality for nonzero sequences with `∑ aₘ^p` and
  `∑ bₙ^q` finite.

## Method

The inequality for integrals, `TauCeti.hilbert_lintegral_le`, is applied to the step functions equal
to `aₘ wₘ^(-1/p)` on `(Wₘ₋₁, Wₘ]` and to `bₙ vₙ^(-1/q)` on `(Vₙ₋₁, Vₙ]`, whose norms are at most
those of `a` and `b`; on the product of these two intervals `1 / (x + y)` is at least
`1 / (Wₘ + Vₙ)`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 321, p. 231.
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti

/-- The interval `(Wₘ₋₁, Wₘ]` between two consecutive partial sums of the weights `w`; it is empty
when `Wₘ = ∞`. -/
private noncomputable def weightCell (w : ℕ → ℝ≥0∞) (m : ℕ) : Set ℝ :=
  Ioc (∑ k ∈ range m, w k).toReal (∑ k ∈ range (m + 1), w k).toReal

private theorem measurableSet_weightCell (w : ℕ → ℝ≥0∞) (m : ℕ) : MeasurableSet (weightCell w m) :=
  measurableSet_Ioc

private theorem weightCell_subset_Ioi (w : ℕ → ℝ≥0∞) (m : ℕ) : weightCell w m ⊆ Ioi 0 :=
  fun _ hx ↦ ENNReal.toReal_nonneg.trans_lt hx.1

private theorem pairwise_disjoint_weightCell (w : ℕ → ℝ≥0∞) :
    Pairwise fun m n ↦ Disjoint (weightCell w m) (weightCell w n) := by
  refine (pairwise_disjoint_on _).2 fun m n hmn ↦ disjoint_left.2 fun x hm hn ↦ ?_
  have htop : ∑ k ∈ range (n + 1), w k ≠ ⊤ := fun h ↦ by
    have hx := (weightCell_subset_Ioi w n hn).trans_le hn.2
    rw [h, ENNReal.toReal_top] at hx
    exact lt_irrefl _ hx
  have hle : (∑ k ∈ range (m + 1), w k).toReal ≤ (∑ k ∈ range n, w k).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top htop (sum_le_sum_of_subset (range_mono n.le_succ)))
      (sum_le_sum_of_subset (range_mono hmn))
  exact (hm.2.trans hle).not_gt hn.1

private theorem volume_weightCell {w : ℕ → ℝ≥0∞} {m : ℕ} (h : ∑ k ∈ range (m + 1), w k ≠ ⊤) :
    volume (weightCell w m) = w m := by
  rw [sum_range_succ] at h
  obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.1 h
  rw [weightCell, Real.volume_Ioc, sum_range_succ, ENNReal.toReal_add h₁ h₂, add_sub_cancel_left,
    ENNReal.ofReal_toReal h₂]

private theorem volume_weightCell_le (w : ℕ → ℝ≥0∞) (m : ℕ) : volume (weightCell w m) ≤ w m := by
  by_cases h : ∑ k ∈ range (m + 1), w k = ⊤
  · rw [weightCell, h, ENNReal.toReal_top, Ioc_eq_empty ENNReal.toReal_nonneg.not_gt, measure_empty]
    exact zero_le
  · exact (volume_weightCell h).le

/-- The step function equal to `aₘ wₘ^(-1/p)` on the interval `(Wₘ₋₁, Wₘ]`, for every `m`, and to
`0` elsewhere. -/
private noncomputable def weightStep (p : ℝ) (w a : ℕ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑' m, (weightCell w m).indicator (fun _ ↦ a m * w m ^ (-p⁻¹)) x

@[fun_prop]
private theorem measurable_weightStep (p : ℝ) (w a : ℕ → ℝ≥0∞) : Measurable (weightStep p w a) :=
  Measurable.tsum fun m ↦ measurable_const.indicator (measurableSet_weightCell w m)

private theorem weightStep_of_mem {p : ℝ} {w a : ℕ → ℝ≥0∞} {m : ℕ} {x : ℝ}
    (hx : x ∈ weightCell w m) : weightStep p w a x = a m * w m ^ (-p⁻¹) := by
  rw [weightStep, tsum_eq_single m fun n hn ↦ indicator_of_notMem
    (disjoint_left.1 (pairwise_disjoint_weightCell w hn.symm) hx) _, indicator_of_mem hx]

/-- The step function has `∫₀^∞ f^p ≤ ∑ aₘ^p`. -/
private theorem lintegral_weightStep_rpow_le {p : ℝ} (hp : 0 ≤ p) (w a : ℕ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, weightStep p w a x ^ p ≤ ∑' m, a m ^ p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hsupp : Function.support (fun x ↦ weightStep p w a x ^ p) ⊆ ⋃ m, weightCell w m := by
    refine Function.support_subset_iff'.2 fun x hx ↦ ?_
    have h0 : weightStep p w a x = 0 := tsum_eq_zero_iff.2 fun m ↦
      indicator_of_notMem (fun h ↦ hx (mem_iUnion_of_mem m h)) _
    rw [h0, ENNReal.zero_rpow_of_pos hp]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← setLIntegral_eq_of_support_subset hsupp,
    lintegral_iUnion (measurableSet_weightCell w) (pairwise_disjoint_weightCell w)]
  refine tsum_le_tsum fun m ↦ ?_
  rw [setLIntegral_congr_fun (measurableSet_weightCell w m) fun x hx ↦ by
    rw [weightStep_of_mem hx], setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_neg_one, mul_assoc]
  exact mul_le_of_le_one_right' ((mul_le_mul_right (volume_weightCell_le w m) _).trans
    (ENNReal.inv_mul_le_one _))

/-- The right side of Hilbert's inequality for the step functions is at most the one for the
sequences. -/
private theorem const_mul_norm_weightStep_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (C : ℝ≥0∞)
    (w v a b : ℕ → ℝ≥0∞) :
    C * (∫⁻ x in Ioi 0, weightStep p w a x ^ p) ^ p⁻¹ *
        (∫⁻ y in Ioi 0, weightStep q v b y ^ q) ^ q⁻¹ ≤
      C * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by
  gcongr
  exacts [lintegral_weightStep_rpow_le hp w a, lintegral_weightStep_rpow_le hq v b]

/-- On an interval of finite length `wₘ` the step function `aₘ wₘ^(-1/p)` has integral
`wₘ^(1/q) aₘ`. -/
private theorem mul_rpow_neg_inv_mul_volume {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : ℕ → ℝ≥0∞} (a : ℕ → ℝ≥0∞) {m : ℕ} (h : ∑ k ∈ range (m + 1), w k ≠ ⊤) :
    a m * w m ^ (-p⁻¹) * volume (weightCell w m) = w m ^ q⁻¹ * a m := by
  rw [volume_weightCell h, mul_assoc, mul_comm]
  congr 1
  rcases eq_or_ne (w m) 0 with h0 | h0
  · rw [h0, mul_zero, ENNReal.zero_rpow_of_pos hpq.symm.inv_pos]
  · have hw : w m ≠ ⊤ := ENNReal.sum_ne_top.1 h m (self_mem_range_succ m)
    nth_rw 2 [← ENNReal.rpow_one (w m)]
    rw [← ENNReal.rpow_add _ _ h0 hw, neg_add_eq_sub, hpq.one_sub_inv]

/-- Each term of the weighted series is at most the integral over a product of two intervals of the
bilinear form of the step functions. -/
private theorem weighted_term_le {p q : ℝ} (hpq : p.HolderConjugate q) (w v a b : ℕ → ℝ≥0∞)
    (m n : ℕ) :
    w m ^ q⁻¹ * v n ^ p⁻¹ * (a m * b n) /
        (∑ k ∈ range (m + 1), w k + ∑ k ∈ range (n + 1), v k) ≤
      ∫⁻ x in weightCell w m, ∫⁻ y in weightCell v n,
        weightStep p w a x * weightStep q v b y / ENNReal.ofReal (x + y) := by
  by_cases h : ∑ k ∈ range (m + 1), w k + ∑ k ∈ range (n + 1), v k = ⊤
  · rw [h, ENNReal.div_top]
    exact zero_le
  obtain ⟨hw, hv⟩ := ENNReal.add_ne_top.1 h
  calc _ = ∫⁻ _ in weightCell w m, ∫⁻ _ in weightCell v n,
        a m * w m ^ (-p⁻¹) * (b n * v n ^ (-q⁻¹)) /
          (∑ k ∈ range (m + 1), w k + ∑ k ∈ range (n + 1), v k) := by
        rw [setLIntegral_const, setLIntegral_const, mul_mul_mul_comm,
          ← mul_rpow_neg_inv_mul_volume hpq a hw, ← mul_rpow_neg_inv_mul_volume hpq.symm b hv]
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := by
        refine setLIntegral_mono' (measurableSet_weightCell w m) fun x hx ↦
          setLIntegral_mono' (measurableSet_weightCell v n) fun y hy ↦ ?_
        rw [weightStep_of_mem hx, weightStep_of_mem hy]
        refine ENNReal.div_le_div_left (ENNReal.ofReal_add_le.trans ?_) _
        exact add_le_add (ENNReal.ofReal_le_of_le_toReal hx.2) (ENNReal.ofReal_le_of_le_toReal hy.2)

/-- The weighted series is at most the bilinear form of the step functions. -/
private theorem tsum_weighted_le_lintegral {p q : ℝ} (hpq : p.HolderConjugate q)
    (w v a b : ℕ → ℝ≥0∞) :
    ∑' m, ∑' n, w m ^ q⁻¹ * v n ^ p⁻¹ * (a m * b n) /
        (∑ k ∈ range (m + 1), w k + ∑ k ∈ range (n + 1), v k) ≤
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
        weightStep p w a x * weightStep q v b y / ENNReal.ofReal (x + y) := by
  have hcells (w : ℕ → ℝ≥0∞) (F : ℝ → ℝ≥0∞) :
      ∑' m, ∫⁻ x in weightCell w m, F x ≤ ∫⁻ x in Ioi 0, F x := by
    rw [← lintegral_iUnion (measurableSet_weightCell w) (pairwise_disjoint_weightCell w)]
    exact lintegral_mono_set (iUnion_subset (weightCell_subset_Ioi w))
  refine (tsum_le_tsum fun m ↦ ?_).trans (hcells w _)
  calc _ ≤ ∑' n, ∫⁻ x in weightCell w m, ∫⁻ y in weightCell v n,
        weightStep p w a x * weightStep q v b y / ENNReal.ofReal (x + y) :=
        tsum_le_tsum fun n ↦ weighted_term_le hpq w v a b m n
    _ ≤ ∫⁻ x in weightCell w m, ∑' n, ∫⁻ y in weightCell v n,
        weightStep p w a x * weightStep q v b y / ENNReal.ofReal (x + y) :=
        (lintegral_tsum fun n ↦ (Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦
          weightStep p w a z.1 * weightStep q v b z.2 / ENNReal.ofReal (z.1 + z.2))
          (by fun_prop)).aemeasurable).symm.le
    _ ≤ _ := lintegral_mono fun x ↦ hcells v _

/-- **Hilbert's inequality for series with weights** (Hardy–Littlewood–Pólya, Theorem 321): for
conjugate exponents `p` and `q`, weights `w`, `v` with partial sums `Wₘ = w₀ + ⋯ + wₘ` and
`Vₙ = v₀ + ⋯ + vₙ`, and all sequences `a`, `b` in `ℝ≥0∞`,
`∑ₘ ∑ₙ wₘ^(1/q) vₙ^(1/p) aₘ bₙ / (Wₘ + Vₙ) ≤ π / sin (π / p) ‖a‖_p ‖b‖_q`. -/
theorem hilbert_tsum_weighted_le {p q : ℝ} (hpq : p.HolderConjugate q) (w v a b : ℕ → ℝ≥0∞) :
    ∑' m, ∑' n, w m ^ q⁻¹ * v n ^ p⁻¹ * (a m * b n) /
        (∑ k ∈ range (m + 1), w k + ∑ k ∈ range (n + 1), v k) ≤
      ENNReal.ofReal (π / Real.sin (π / p)) * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by
  calc _ ≤ _ := tsum_weighted_le_lintegral hpq w v a b
    _ ≤ _ := hilbert_lintegral_le hpq (measurable_weightStep p w a).aemeasurable
        (measurable_weightStep q v b).aemeasurable
    _ ≤ _ := const_mul_norm_weightStep_le hpq.nonneg hpq.symm.nonneg _ w v a b

/-- **Hilbert's inequality for series with weights is strict** (Hardy–Littlewood–Pólya,
Theorem 321): for conjugate exponents `p` and `q`, weights `w`, `v` in `ℝ≥0∞` with partial sums
`Wₘ = w₀ + ⋯ + wₘ` and `Vₙ = v₀ + ⋯ + vₙ`, and nonzero sequences `a`, `b` with `∑ aₘ^p` and
`∑ bₙ^q` finite,
`∑ₘ ∑ₙ wₘ^(1/q) vₙ^(1/p) aₘ bₙ / (Wₘ + Vₙ) < π / sin (π / p) ‖a‖_p ‖b‖_q`. -/
theorem hilbert_tsum_weighted_lt {p q : ℝ} (hpq : p.HolderConjugate q) (w v : ℕ → ℝ≥0∞)
    {a b : ℕ → ℝ≥0∞} (ha : ∑' m, a m ^ p ≠ ⊤) (hb : ∑' n, b n ^ q ≠ ⊤) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) :
    ∑' m, ∑' n, w m ^ q⁻¹ * v n ^ p⁻¹ * (a m * b n) /
        (∑ k ∈ range (m + 1), w k + ∑ k ∈ range (n + 1), v k) <
      ENNReal.ofReal (π / Real.sin (π / p)) * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by
  have hsin : 0 < Real.sin (π / p) := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hpq.pos)
    (div_lt_self Real.pi_pos hpq.lt)
  have hC : ENNReal.ofReal (π / Real.sin (π / p)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos Real.pi_pos hsin)).ne'
  have hpos {r : ℝ} {c : ℕ → ℝ≥0∞} (hr : 0 < r) (hc : c ≠ 0) : (∑' m, c m ^ r) ^ r⁻¹ ≠ 0 :=
    (ENNReal.rpow_eq_zero_iff_of_pos (inv_pos.2 hr)).not.2 fun h ↦ hc <| funext fun m ↦
      (ENNReal.rpow_eq_zero_iff_of_pos hr).1 (tsum_eq_zero_iff.1 h m)
  have hrhs := pos_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero hC (hpos hpq.pos ha0))
    (hpos hpq.symm.pos hb0))
  have hF := lintegral_weightStep_rpow_le hpq.nonneg w a
  have hG := lintegral_weightStep_rpow_le hpq.symm.nonneg v b
  have hfm := (measurable_weightStep p w a).aemeasurable (μ := volume.restrict (Ioi 0))
  have hgm := (measurable_weightStep q v b).aemeasurable (μ := volume.restrict (Ioi 0))
  refine (tsum_weighted_le_lintegral hpq w v a b).trans_lt ?_
  -- If one of the step functions vanishes almost everywhere, the left side is `0`.
  rcases eq_or_ne (∫⁻ x in Ioi 0, weightStep p w a x ^ p) 0 with hF0 | hF0
  · refine (hilbert_lintegral_le hpq hfm hgm).trans_lt ?_
    rwa [hF0, ENNReal.zero_rpow_of_pos hpq.inv_pos, mul_zero, zero_mul]
  rcases eq_or_ne (∫⁻ y in Ioi 0, weightStep q v b y ^ q) 0 with hG0 | hG0
  · refine (hilbert_lintegral_le hpq hfm hgm).trans_lt ?_
    rwa [hG0, ENNReal.zero_rpow_of_pos hpq.symm.inv_pos, mul_zero]
  exact (hilbert_lintegral_lt hpq hfm hgm hF0 (ne_top_of_le_ne_top ha hF) hG0
    (ne_top_of_le_ne_top hb hG)).trans_le
      (const_mul_norm_weightStep_le hpq.nonneg hpq.symm.nonneg _ w v a b)

end TauCeti
