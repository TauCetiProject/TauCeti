/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Weighted least squares over the constants for series

Let `w ≥ 0` be a family of weights and `h` a family of vectors of a real Hilbert space, both
indexed by an arbitrary type. The weighted mean `(∑ w)⁻¹ • ∑ w • h` minimizes
`∑ⱼ ‖hⱼ - g‖² wⱼ` over the vectors `g`, since `∑ⱼ wⱼ (hⱼ - m) = 0` for the weighted mean `m`, so
that `∑ⱼ ‖hⱼ - g‖² wⱼ = ∑ⱼ ‖hⱼ - m‖² wⱼ + ‖m - g‖² ∑ⱼ wⱼ`. The sums of squares are compared in
`ℝ≥0∞`, where they always exist.

## Main results

* `TauCeti.summable_smul_of_summable_norm_sq_mul`: if `∑ w` and `∑ ‖h‖² w` converge, then so does
  `∑ w • h`.
* `TauCeti.summable_norm_sub_sq_mul`: if `∑ ‖a‖² w` and `∑ ‖b‖² w` converge, then so does
  `∑ ‖a - b‖² w`.
* `TauCeti.tsum_ofReal_norm_sub_mean_le_of_summable`: the weighted mean is the best constant, for
  summable weights.
* `TauCeti.tsum_ofReal_norm_sub_mean_le`: the same for arbitrary weights, if `∑ ‖h‖² w` converges.
-/

public section

open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {ι E : Type*} {w : ι → ℝ} {h : ι → E}

/-- If the real weights `w` are summable and `∑ ‖h‖² w` converges, then the family `w • h` is
summable. -/
theorem summable_smul_of_summable_norm_sq_mul [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hw : Summable w) (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) :
    Summable fun j ↦ w j • h j := by
  refine Summable.of_norm_bounded (hwh.abs.add hw.abs) fun j ↦ ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  have h1 : ‖h j‖ ≤ ‖h j‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖h j‖ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (w j))]

/-- If `∑ ‖a‖² w` and `∑ ‖b‖² w` converge, then so does `∑ ‖a - b‖² w`. -/
theorem summable_norm_sub_sq_mul [SeminormedAddCommGroup E] {a b : ι → E}
    (ha : Summable fun j ↦ ‖a j‖ ^ 2 * w j) (hb : Summable fun j ↦ ‖b j‖ ^ 2 * w j) :
    Summable fun j ↦ ‖a j - b j‖ ^ 2 * w j := by
  refine Summable.of_norm_bounded ((ha.abs.add hb.abs).mul_left 2) fun j ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  have h1 : ‖a j - b j‖ ^ 2 ≤ 2 * ‖a j‖ ^ 2 + 2 * ‖b j‖ ^ 2 := by
    nlinarith [norm_sub_le (a j) (b j), norm_nonneg (a j - b j), sq_nonneg (‖a j‖ - ‖b j‖)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (w j))]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Weighted least squares over the constants**, for summable weights `w ≥ 0`: the weighted mean
`(∑ w)⁻¹ • ∑ w • h` minimizes `∑ⱼ ‖hⱼ - g‖² wⱼ` over `g`. If `∑ ‖h‖² w` diverges, the sum is
infinite for every `g`. -/
theorem tsum_ofReal_norm_sub_mean_le_of_summable (hw : ∀ j, 0 ≤ w j) (hws : Summable w) (g : E) :
    ∑' j, ENNReal.ofReal (‖h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 * w j) ≤
      ∑' j, ENNReal.ofReal (‖h j - g‖ ^ 2 * w j) := by
  set m := (∑' j, w j)⁻¹ • ∑' j, w j • h j with hm
  have hnn (z : E) (j : ι) : 0 ≤ ‖h j - z‖ ^ 2 * w j := mul_nonneg (sq_nonneg _) (hw j)
  by_cases hfin : ∑' j, ENNReal.ofReal (‖h j - g‖ ^ 2 * w j) = ∞
  · exact hfin ▸ le_top
  have hsg : Summable fun j ↦ ‖h j - g‖ ^ 2 * w j := by
    simpa only [ENNReal.toReal_ofReal (hnn g _)] using ENNReal.summable_toReal hfin
  have hsum (z : E) : Summable fun j ↦ ‖h j - z‖ ^ 2 * w j := by
    simpa only [sub_sub_sub_cancel_right] using
      summable_norm_sub_sq_mul hsg (b := fun _ ↦ z - g) (hws.mul_left _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (hnn m) (hsum m),
    ← ENNReal.ofReal_tsum_of_nonneg (hnn g) (hsum g)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hW : ∑' j, w j = 0
  · have hw0 (j : ι) : w j = 0 := le_antisymm (hW ▸ hws.le_tsum j fun k _ ↦ hw k) (hw j)
    simp [hw0]
  -- The cross terms sum to `0`, since `∑ w • (h - m) = 0`.
  have hwh : Summable fun j ↦ w j • h j :=
    summable_smul_of_summable_norm_sq_mul hws (by simpa using hsum 0)
  have hcross : HasSum (fun j ↦ w j • (h j - m)) 0 := by
    have h0 : (∑' j, w j) • m = ∑' j, w j • h j := by rw [hm, smul_inv_smul₀ hW]
    simpa only [smul_sub, h0, sub_self] using hwh.hasSum.sub (hws.hasSum.smul_const m)
  have hinner : HasSum (fun j ↦ 2 * (w j * ⟪m - g, h j - m⟫_ℝ)) 0 := by
    simpa only [innerSL_apply_apply, inner_smul_right, map_zero, mul_zero] using
      ((innerSL ℝ (m - g)).hasSum hcross).mul_left 2
  have hid (j : ι) : ‖h j - g‖ ^ 2 * w j =
      ‖h j - m‖ ^ 2 * w j + ‖m - g‖ ^ 2 * w j + 2 * (w j * ⟪m - g, h j - m⟫_ℝ) := by
    have hsplit : h j - g = (m - g) + (h j - m) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have htot : HasSum (fun j ↦ ‖h j - g‖ ^ 2 * w j)
      (∑' j, ‖h j - m‖ ^ 2 * w j + ‖m - g‖ ^ 2 * ∑' j, w j) := by
    simpa only [hid, add_zero] using
      ((hsum m).hasSum.add (hws.hasSum.mul_left (‖m - g‖ ^ 2))).add hinner
  rw [htot.tsum_eq]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (tsum_nonneg hw))

/-- **Weighted least squares over the constants.** For weights `w ≥ 0` and vectors `h` with
`∑ ‖h‖² w < ∞`, the weighted mean `(∑ w)⁻¹ • ∑ w • h` minimizes `∑ⱼ ‖hⱼ - g‖² wⱼ` over `g`. If the
weights are not summable, the mean takes the junk value `0`, and every `g ≠ 0` gives an infinite
sum. -/
theorem tsum_ofReal_norm_sub_mean_le (hw : ∀ j, 0 ≤ w j)
    (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) (g : E) :
    ∑' j, ENNReal.ofReal (‖h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 * w j) ≤
      ∑' j, ENNReal.ofReal (‖h j - g‖ ^ 2 * w j) := by
  by_cases hws : Summable w
  · exact tsum_ofReal_norm_sub_mean_le_of_summable hw hws g
  rw [tsum_eq_zero_of_not_summable hws, inv_zero, zero_smul]
  rcases eq_or_ne g 0 with rfl | hg
  · exact le_rfl
  refine le_top.trans_eq (Eq.symm ?_)
  by_contra hfin
  -- Otherwise `∑ ‖g‖² w` converges, hence so does `∑ w`.
  have hs : Summable fun j ↦ ‖h j - g‖ ^ 2 * w j := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (hw _))] using
      ENNReal.summable_toReal hfin
  have hg2 : Summable fun j ↦ ‖g‖ ^ 2 * w j := by
    simpa only [sub_sub_cancel] using summable_norm_sub_sq_mul hwh hs
  exact hws ((summable_mul_left_iff (by simpa using hg)).1 hg2)

end TauCeti
