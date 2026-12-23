/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.Normed.Module.InfiniteSum

/-!
# Weighted least squares over the constants for series

Let `w ≥ 0` be a family of weights and `h` a family of vectors of a real Hilbert space, both
indexed by an arbitrary type. If `∑ w` converges or `∑ ‖h‖² w` converges, then the weighted mean
`m = (∑ w)⁻¹ • ∑ w • h` minimizes `∑ⱼ ‖hⱼ - g‖² wⱼ` over the vectors `g`. The sums of squares are
compared in `ℝ≥0∞`, where they always exist.

If both series converge, then `∑ⱼ wⱼ (hⱼ - m) = 0`, so the cross terms cancel and
`∑ⱼ ‖hⱼ - g‖² wⱼ = ∑ⱼ ‖hⱼ - m‖² wⱼ + ‖m - g‖² ∑ⱼ wⱼ`. If only `∑ w` converges, the sum of squares
is infinite for every `g`. If only `∑ ‖h‖² w` converges, then `m` takes the junk value `0`, and the
sum of squares is infinite for every `g ≠ 0`.

## Main results

* `TauCeti.tsum_ofReal_norm_sub_mean_sq_mul_le_of_summable`: the weighted mean is the best constant
  for summable weights.
* `TauCeti.tsum_ofReal_norm_sub_mean_sq_mul_le`: the same for any weights if `∑ ‖h‖² w` converges.
-/

public section

open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {w : ι → ℝ} {h : ι → E}

/-- **Weighted least squares over the constants**, for summable weights `w ≥ 0`: the weighted mean
`(∑ w)⁻¹ • ∑ w • h` minimizes `∑ⱼ ‖hⱼ - g‖² wⱼ` over `g`. If `∑ ‖h‖² w` diverges, the sum is
infinite for every `g`. -/
theorem tsum_ofReal_norm_sub_mean_sq_mul_le_of_summable (hw : ∀ j, 0 ≤ w j)
    (hws : Summable w) (g : E) :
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
theorem tsum_ofReal_norm_sub_mean_sq_mul_le (hw : ∀ j, 0 ≤ w j)
    (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) (g : E) :
    ∑' j, ENNReal.ofReal (‖h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 * w j) ≤
      ∑' j, ENNReal.ofReal (‖h j - g‖ ^ 2 * w j) := by
  by_cases hws : Summable w
  · exact tsum_ofReal_norm_sub_mean_sq_mul_le_of_summable hw hws g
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
