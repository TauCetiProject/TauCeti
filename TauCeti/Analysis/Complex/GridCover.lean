/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Cover
public import TauCeti.Analysis.Normed.Group.Cover
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval

/-!
# Covering thin tilted rectangles in ℂ by square-grid discs

Fix `w : ℂ` and `s ≥ 0`. The points `z` with `‖z‖ ≤ ‖w‖` and `|Im (z / w)| ≤ s` lie in a
rectangle aligned with `w`, of side `2 ‖w‖` along `w` and side `2 s ‖w‖` across it. For a mesh
`δ > 0`, the square grid `w δ (j + k i)` with integers `j`, `k` covers this rectangle at radius
`δ ‖w‖` using at most `(2 / δ + 2) (2 s / δ + 2)` of its points. Unlike Mathlib's
`Complex.Rectangle`, this rectangle need not be axis-parallel.

## Main results

* `Complex.norm_sub_mul_round_le`: rounding the real and imaginary parts of `u / δ` to the nearest
  integers `j`, `k` gives a grid point `δ (j + k i)` within distance `δ` of `u`, for `δ > 0`.
* `Complex.exists_isCover_setOf_norm_le_abs_im_div_le`: the points `z` with `‖z‖ ≤ ‖w‖` and
  `|Im (z / w)| ≤ s` are covered at radius `δ ‖w‖` by at most `(2 / δ + 2) (2 s / δ + 2)` points.
* `Complex.abs_im_div_le_one_of_norm_le`: `|Im (z / w)| ≤ 1` whenever `‖z‖ ≤ ‖w‖`.
* `Complex.card_le_card_filter_norm_le_mul_of_abs_im_div_le`: a finite set `A` of such points has
  at most `(2 / δ + 2) (2 s / δ + 2)` times as many elements as there are differences of elements
  of `A` of norm at most `2 δ ‖w‖`.

## Implementation notes

This is Step 3 of Tao and Vu's lacunarity lemma (Lemma 7.1). There `wᵢ` has maximal norm in a
finite set `Qᵢ`, and a secondary vector `wᵢ'` maximizes `Kᵢ = 1 + K |Im (wᵢ' / wᵢ)|` over `Qᵢ`.
So `Qᵢ` lies in the set above with `w = wᵢ` and `s = (Kᵢ - 1) / K`. With the mesh `δ = 1 / (2 K)`,
the theorem covers `Qᵢ` by at most `(4 K + 2) (4 Kᵢ - 2)` discs of radius `‖wᵢ‖ / (2 K)`, which
is their bound `O(K Kᵢ)`. Their pigeonhole Lemma 6.4
(`Metric.IsCover.card_le_card_filter_norm_le_mul_card`) turns such a cover into the lower bound
`#Qᵢ₊₁ ≫ #Qᵢ / (K Kᵢ)`, which is
`Complex.card_le_card_filter_norm_le_mul_of_abs_im_div_le`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Lemma 7.1 (Step 3 of its proof), https://arxiv.org/abs/0708.2895.
-/

public section

open Metric
open scoped NNReal

namespace Complex

/-- **Rounding to the square grid `δ (ℤ + ℤ i)`.** Rounding the real and imaginary parts of
`u / δ` to the nearest integers moves `u` by at most `δ`. -/
theorem norm_sub_mul_round_le (u : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖u - δ * ((round (u.re / δ) : ℂ) + round (u.im / δ) * I)‖ ≤ δ := by
  have hround (x : ℝ) : |x - δ * round (x / δ)| ≤ δ / 2 := by
    have h := abs_sub_round (x / δ)
    rw [show x - δ * round (x / δ) = δ * (x / δ - round (x / δ)) by field_simp, abs_mul,
      abs_of_pos hδ]
    nlinarith
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, intCast_re,
    intCast_im, I_re, I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
  linarith [hround u.re, hround u.im]

/-- **Covering a thin rectangle aligned with `w`.** For a mesh `δ > 0` and `s ≥ 0`, the points
`z` with `‖z‖ ≤ ‖w‖` and `|Im (z / w)| ≤ s` are covered at radius `δ ‖w‖` by a finite set of at
most `(2 / δ + 2) (2 s / δ + 2)` points. -/
theorem exists_isCover_setOf_norm_le_abs_im_div_le (w : ℂ) {δ : ℝ≥0} (hδ : 0 < δ) {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ C : Finset ℂ, (C.card : ℝ) ≤ (2 / δ + 2) * (2 * s / δ + 2) ∧
      IsCover (δ * ‖w‖₊) {z : ℂ | ‖z‖ ≤ ‖w‖ ∧ |(z / w).im| ≤ s} C := by
  classical
  have hδ' : (0 : ℝ) < δ := hδ
  -- Rounding a real number of absolute value at most `c` lands in `[-⌊c + 1/2⌋, ⌊c + 1/2⌋]`,
  -- an integer interval with at most `2 c + 2` elements.
  have hmem (x c : ℝ) (hx : |x| ≤ c) : round x ∈ Finset.Icc (-⌊c + 1 / 2⌋) ⌊c + 1 / 2⌋ := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_sub_round x)
    obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
    rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.le_floor]
    push_cast
    constructor <;> linarith
  have hcard (c : ℝ) (hc : 0 ≤ c) :
      ((Finset.Icc (-⌊c + 1 / 2⌋) ⌊c + 1 / 2⌋).card : ℝ) ≤ 2 * c + 2 := by
    have h₀ : 0 ≤ ⌊c + 1 / 2⌋ := Int.floor_nonneg.2 (by positivity)
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (c + 1 / 2)]
  refine ⟨((Finset.Icc (-⌊1 / (δ : ℝ) + 1 / 2⌋) ⌊1 / (δ : ℝ) + 1 / 2⌋) ×ˢ
      (Finset.Icc (-⌊s / δ + 1 / 2⌋) ⌊s / δ + 1 / 2⌋)).image
      fun p : ℤ × ℤ ↦ w * δ * (p.1 + p.2 * I), ?_, ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Nat.cast_mul]
    refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity)
    · simpa [div_eq_mul_inv] using hcard (1 / δ) (by positivity)
    · simpa [mul_div_assoc] using hcard (s / δ) (by positivity)
  · refine isCover_iff_subset_iUnion_closedBall.2 fun z ⟨hzw, hzs⟩ ↦ ?_
    have hu : ‖z / w‖ ≤ 1 := by
      rw [Complex.norm_div]
      exact div_le_one_of_le₀ hzw (norm_nonneg w)
    have hz : z = w * (z / w) := by
      rcases eq_or_ne w 0 with rfl | hw
      · simpa using hzw
      · rw [mul_div_cancel₀ z hw]
    have hj := hmem ((z / w).re / δ) (1 / δ) <| by
      rw [abs_div, abs_of_pos hδ']
      exact div_le_div_of_nonneg_right ((abs_re_le_norm _).trans hu) hδ'.le
    have hk := hmem ((z / w).im / δ) (s / δ) <| by
      rw [abs_div, abs_of_pos hδ']
      exact div_le_div_of_nonneg_right hzs hδ'.le
    refine Set.mem_iUnion₂.2 ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mk_mem_product hj hk)), ?_⟩
    rw [mem_closedBall, dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_comm (δ : ℝ)]
    calc ‖z - w * δ * ((round ((z / w).re / δ) : ℂ) + round ((z / w).im / δ) * I)‖
        = ‖w‖ * ‖z / w - δ * ((round ((z / w).re / δ) : ℂ) + round ((z / w).im / δ) * I)‖ := by
          rw [← Complex.norm_mul, mul_sub, ← hz, mul_assoc]
      _ ≤ ‖w‖ * δ := mul_le_mul_of_nonneg_left (norm_sub_mul_round_le _ hδ') (norm_nonneg w)

/-- Points no longer than `w` satisfy `|Im (z / w)| ≤ 1`. So for `s ≥ 1` the condition
`|Im (z / w)| ≤ s` holds on the whole closed disc of radius `‖w‖`. -/
theorem abs_im_div_le_one_of_norm_le {z w : ℂ} (h : ‖z‖ ≤ ‖w‖) : |(z / w).im| ≤ 1 :=
  (abs_im_le_norm _).trans (by rw [Complex.norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))

open Finset in
open scoped Pointwise in
/-- **Short differences in a thin rectangle aligned with `w`.** For a mesh `δ > 0`, a finite set
`A` of points `z` with `‖z‖ ≤ ‖w‖` and `|Im (z / w)| ≤ s` has at most
`(2 / δ + 2) (2 s / δ + 2)` times as many elements as there are differences `x - y` of elements
of `A` with `‖x - y‖ ≤ 2 δ ‖w‖`. -/
theorem card_le_card_filter_norm_le_mul_of_abs_im_div_le {A : Finset ℂ} {w : ℂ} {δ s : ℝ}
    (hδ : 0 < δ) (hA : ∀ z ∈ A, ‖z‖ ≤ ‖w‖ ∧ |(z / w).im| ≤ s) :
    (#A : ℝ) ≤ #{x ∈ A - A | ‖x‖ ≤ 2 * δ * ‖w‖} * ((2 / δ + 2) * (2 * s / δ + 2)) := by
  classical
  -- for `s < 0` the set `A` is empty
  rcases lt_or_ge s 0 with hs | hs
  · obtain rfl : A = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ ((abs_nonneg _).trans (hA z hz).2).not_gt hs
    simp
  have hδ' : (δ.toNNReal : ℝ) = δ := Real.coe_toNNReal _ hδ.le
  obtain ⟨C, hC, hcov⟩ :=
    exists_isCover_setOf_norm_le_abs_im_div_le w (Real.toNNReal_pos.2 hδ) hs
  rw [hδ'] at hC
  have h := Metric.IsCover.card_le_card_filter_norm_le_mul_card
    (Metric.IsCover.anti (fun z hz ↦ hA z hz) hcov)
  -- the radius `2 (δ ‖w‖₊)` of the pigeonhole lemma, as a real number
  have hr : #{x ∈ A - A | ‖x‖ ≤ 2 * ((δ.toNNReal * ‖w‖₊ : ℝ≥0) : ℝ)} ≤
      #{x ∈ A - A | ‖x‖ ≤ 2 * δ * ‖w‖} := card_le_card fun x hx ↦ by
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.trans_eq ?_⟩
    rw [NNReal.coe_mul, hδ', coe_nnNorm, mul_assoc]
  calc (#A : ℝ) ≤ #{x ∈ A - A | ‖x‖ ≤ 2 * δ * ‖w‖} * #C := by
        exact_mod_cast h.trans (Nat.mul_le_mul_right _ hr)
    _ ≤ _ := by gcongr

end Complex
