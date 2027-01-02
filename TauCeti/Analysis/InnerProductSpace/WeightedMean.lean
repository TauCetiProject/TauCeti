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

* `TauCeti.norm_tsum_smul_sq_le`: the Cauchy-Schwarz inequality
  `‖∑ w • h‖² ≤ (∑ w) (∑ ‖h‖² w)`, in any real normed space.
* `TauCeti.hasSum_smul_sub_mean`: the normal equation `∑ⱼ wⱼ (hⱼ - m) = 0`, in any real normed
  space, if `∑ w` and `∑ w • h` converge.
* `TauCeti.mul_norm_sub_mean_sq_mul_le`: the bound
  `wᵢ · ‖hᵢ - m‖² wᵢ ≤ (∑_{j ≠ i} wⱼ) (∑_{j ≠ i} ‖hⱼ - m‖² wⱼ)` for the share of one point in the
  sum of squares, in any real Banach space, if `∑ w` and `∑ ‖h‖² w` converge.
* `TauCeti.tsum_mul_norm_mean_sub_mean_sq_le`: the bound
  `(∑ w) ‖m' - m‖² ≤ A⁻² ∑ r² ‖h - m‖² w` for the difference of the means of the same vectors with
  weights `w` and `v ≥ A w`, `|v - c w| ≤ r w`, in any real Banach space, if all sums converge.
* `TauCeti.tsum_ofReal_norm_sub_mean_sq_mul_le_of_summable`: the weighted mean is the best constant
  for summable weights.
* `TauCeti.tsum_ofReal_norm_sub_mean_sq_mul_le`: the same for any weights if `∑ ‖h‖² w` converges.
-/

public section

open scoped ENNReal InnerProductSpace

namespace TauCeti

section Normed

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ι → ℝ} {h : ι → E}

/-- **The Cauchy-Schwarz inequality for weighted sums of vectors**: for weights `w ≥ 0` such that
`∑ w` and `∑ ‖h‖² w` converge, `‖∑ w • h‖² ≤ (∑ w) (∑ ‖h‖² w)`. -/
theorem norm_tsum_smul_sq_le (hw : ∀ j, 0 ≤ w j) (hws : Summable w)
    (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) :
    ‖∑' j, w j • h j‖ ^ 2 ≤ (∑' j, w j) * ∑' j, ‖h j‖ ^ 2 * w j := by
  have hnn (j : ι) : 0 ≤ ‖h j‖ ^ 2 * w j := mul_nonneg (sq_nonneg _) (hw j)
  by_cases hs : Summable fun j ↦ w j • h j
  swap
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (tsum_nonneg hw) (tsum_nonneg hnn)
  refine le_of_tendsto (hs.hasSum.norm.pow 2) (Filter.Eventually.of_forall fun s ↦ ?_)
  calc ‖∑ j ∈ s, w j • h j‖ ^ 2 ≤ (∑ j ∈ s, ‖w j • h j‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (∑ j ∈ s, w j) * ∑ j ∈ s, ‖h j‖ ^ 2 * w j :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j _ ↦ hw j) (fun j _ ↦ hnn j) fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw j)]
          exact le_of_eq (by ring)
    _ ≤ (∑' j, w j) * ∑' j, ‖h j‖ ^ 2 * w j :=
        mul_le_mul (hws.sum_le_tsum s fun j _ ↦ hw j) (hwh.sum_le_tsum s fun j _ ↦ hnn j)
          (Finset.sum_nonneg fun j _ ↦ hnn j) (tsum_nonneg hw)

/-- **The normal equation.** The deviations from the weighted mean `m = (∑ w)⁻¹ • ∑ w • h` have the
weighted sum `∑ⱼ wⱼ (hⱼ - m) = 0`, for weights `w ≥ 0` such that `∑ w` and `∑ w • h` converge. -/
theorem hasSum_smul_sub_mean (hw : ∀ j, 0 ≤ w j) (hws : Summable w)
    (hwh : Summable fun j ↦ w j • h j) :
    HasSum (fun j ↦ w j • (h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j)) 0 := by
  by_cases hW : ∑' j, w j = 0
  · have hw0 (j : ι) : w j = 0 := le_antisymm (hW ▸ hws.le_tsum j fun k _ ↦ hw k) (hw j)
    simpa only [hw0, zero_smul] using hasSum_zero
  · have h := hwh.hasSum.sub (hws.hasSum.smul_const ((∑' j, w j)⁻¹ • ∑' j, w j • h j))
    simpa only [smul_sub, smul_inv_smul₀ hW, sub_self] using h

/-- **The share of one point in the weighted sum of squares.** Let `w ≥ 0` be weights such that
`∑ w` and `∑ ‖h‖² w` converge, `m = (∑ w)⁻¹ • ∑ w • h` the weighted mean and `i` an index. Then
`wᵢ · ‖hᵢ - m‖² wᵢ ≤ (∑_{j ≠ i} wⱼ) (∑_{j ≠ i} ‖hⱼ - m‖² wⱼ)`: a point that carries most of the
weight carries little of the sum of squares. -/
theorem mul_norm_sub_mean_sq_mul_le [CompleteSpace E] (hw : ∀ j, 0 ≤ w j) (hws : Summable w)
    (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) (i : ι) :
    w i * (‖h i - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 * w i) ≤
      (∑' j : {j // j ≠ i}, w j) *
        ∑' j : {j // j ≠ i}, ‖h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 * w j := by
  have hsum := hasSum_smul_sub_mean hw hws (hws.smul_of_summable_norm_sq_mul hwh)
  set m := (∑' j, w j)⁻¹ • ∑' j, w j • h j
  have hrest : ∑' j : {j // j ≠ i}, w j • (h j - m) = -(w i • (h i - m)) := by
    have h := hsum.summable.sum_add_tsum_subtype_compl {i}
    rw [Finset.sum_singleton, hsum.tsum_eq] at h
    rw [← eq_neg_of_add_eq_zero_right h, ← (Equiv.subtypeEquivRight fun j ↦
      (Finset.mem_singleton (a := i) (b := j)).not).tsum_eq]
    simp only [Equiv.subtypeEquivRight_apply_coe]
  have hsq : Summable fun j ↦ ‖h j - m‖ ^ 2 * w j :=
    hwh.norm_sub_sq_mul (b := fun _ ↦ m) (hws.mul_left _)
  have h := norm_tsum_smul_sq_le (h := fun j : {j // j ≠ i} ↦ h j - m) (fun j ↦ hw j)
    (hws.subtype _) (hsq.subtype _)
  rw [hrest, norm_neg, norm_smul, Real.norm_of_nonneg (hw i)] at h
  exact (le_of_eq (by ring)).trans h

/-- Weights `v` with `|v - c w| ≤ r w` are `c w` plus a perturbation of relative size `r`. -/
private theorem exists_smul_eq_sub_and_norm_sq_mul_le {v r : ι → ℝ} {c : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hr : ∀ j, |v j - c * w j| ≤ r j * w j) (h : ι → E) :
    ∃ y : ι → E, (∀ j, w j • y j = v j • h j - c • w j • h j) ∧
      ∀ j, ‖y j‖ ^ 2 * w j ≤ r j ^ 2 * (‖h j‖ ^ 2 * w j) := by
  refine ⟨fun j ↦ ((v j - c * w j) / w j) • h j, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hwj : w j * ((v j - c * w j) / w j) = v j - c * w j := by
      refine mul_div_cancel_of_imp' fun h0 ↦ abs_nonpos_iff.1 ?_
      simpa [h0] using hr j
    rw [smul_smul, hwj, sub_smul, smul_smul]
  · rcases (hw j).eq_or_lt with h0 | h0
    · simp [← h0]
    rw [norm_smul, mul_pow, mul_assoc, Real.norm_eq_abs, abs_div, abs_of_pos h0]
    gcongr
    exact (div_le_iff₀ h0).2 (hr j)

/-- Under the hypotheses of `tsum_mul_norm_mean_sub_mean_sq_le`, with mean `0` for the weights `w`,
convergence of `∑ v • h` gives that of `∑ w • h`. -/
private theorem summable_smul_of_summable_smul [CompleteSpace E] {v r : ι → ℝ} {A c : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hA : 0 < A) (hwv : ∀ j, A * w j ≤ v j)
    (hr : ∀ j, |v j - c * w j| ≤ r j * w j) (hws : Summable w)
    (hrh : Summable fun j ↦ r j ^ 2 * (‖h j‖ ^ 2 * w j)) (hvh : Summable fun j ↦ v j • h j) :
    Summable fun j ↦ w j • h j := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine hws.smul_of_summable_norm_sq_mul ((hrh.mul_left (A ^ 2)⁻¹).of_nonneg_of_le
      (fun j ↦ mul_nonneg (sq_nonneg _) (hw j)) fun j ↦ ?_)
    rw [le_inv_mul_iff₀ (pow_pos hA 2)]
    rcases (hw j).eq_or_lt with h0 | h0
    · simp [← h0]
    have hAr : A ≤ r j := le_of_mul_le_mul_right
      ((hwv j).trans ((le_abs_self _).trans (by simpa using hr j))) h0
    gcongr
  · obtain ⟨y, hy, hyr⟩ := exists_smul_eq_sub_and_norm_sq_mul_le hw hr h
    have hwy := hws.smul_of_summable_norm_sq_mul
      (hrh.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (hw j)) hyr)
    refine ((hvh.sub hwy).const_smul c⁻¹).congr fun j ↦ ?_
    rw [hy, sub_sub_cancel, inv_smul_smul₀ hc]

/-- **Two weighted means of the same vectors.** Let `w ≥ 0` and `v ≥ A w`, `A > 0`, be
weights with `|v - c w| ≤ r w`, and let `∑ v` converge. The means `m = (∑ w)⁻¹ • ∑ w • h` and
`m' = (∑ v)⁻¹ • ∑ v • h` satisfy `(∑ w) ‖m' - m‖² ≤ A⁻² ∑ r² ‖h - m‖² w`, if this sum converges:
where `v` is nearly proportional to `w`, a point contributes little to the difference. A mean whose
sum `∑ w • h` or `∑ v • h` does not converge is `0`; then both means are `0`. -/
theorem tsum_mul_norm_mean_sub_mean_sq_le [CompleteSpace E] {v r : ι → ℝ} {A c : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hA : 0 < A) (hwv : ∀ j, A * w j ≤ v j)
    (hr : ∀ j, |v j - c * w j| ≤ r j * w j) (hvs : Summable v)
    (hrh : Summable fun j ↦ r j ^ 2 * (‖h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 * w j)) :
    (∑' j, w j) *
        ‖(∑' j, v j)⁻¹ • ∑' j, v j • h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 ≤
      A⁻¹ ^ 2 * ∑' j, r j ^ 2 * (‖h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 * w j) := by
  have hws : Summable w := (hvs.mul_left A⁻¹).of_nonneg_of_le hw fun j ↦
    (le_inv_mul_iff₀ hA).2 (hwv j)
  have hv (j : ι) : 0 ≤ v j := (mul_nonneg hA.le (hw j)).trans (hwv j)
  set m := (∑' j, w j)⁻¹ • ∑' j, w j • h j with hmdef
  obtain ⟨y, hy, hyr⟩ := exists_smul_eq_sub_and_norm_sq_mul_le hw hr fun j ↦ h j - m
  have hys : Summable fun j ↦ ‖y j‖ ^ 2 * w j :=
    hrh.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (hw j)) hyr
  have hwy := hws.smul_of_summable_norm_sq_mul hys
  have hnn : 0 ≤ A⁻¹ ^ 2 * ∑' j, r j ^ 2 * (‖h j - m‖ ^ 2 * w j) :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun j ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hw j)))
  by_cases hwh : Summable fun j ↦ w j • h j
  swap
  · -- Then `m = 0`, and `∑ v • h` does not converge either, so that `m' = 0`.
    have hm0 : m = 0 := by rw [hmdef, tsum_eq_zero_of_not_summable hwh, smul_zero]
    have hvh : ¬Summable fun j ↦ v j • h j := fun hvh ↦ hwh <|
      summable_smul_of_summable_smul hw hA hwv hr hws (by simpa only [hm0, sub_zero] using hrh) hvh
    rw [hm0] at hnn ⊢
    rw [tsum_eq_zero_of_not_summable hvh, smul_zero, sub_zero, norm_zero, zero_pow two_ne_zero,
      mul_zero]
    exact hnn
  have hm : HasSum (fun j ↦ w j • (h j - m)) 0 := hasSum_smul_sub_mean hw hws hwh
  have hvm : HasSum (fun j ↦ v j • (h j - m)) (∑' j, w j • y j) := by
    simpa only [hy, sub_add_cancel, smul_zero, add_zero] using
      hwy.hasSum.add (hm.const_smul c)
  have hvh : Summable fun j ↦ v j • h j := by
    simpa only [smul_sub, sub_add_cancel] using hvm.summable.add (hvs.smul_const m)
  have hm' := (hasSum_smul_sub_mean hv hvs hvh).add
    (hvs.hasSum.smul_const ((∑' j, v j)⁻¹ • ∑' j, v j • h j - m))
  simp only [← smul_add, sub_add_sub_cancel, zero_add] at hm'
  have hCS := norm_tsum_smul_sq_le hw hws hys
  rw [hvm.unique hm', norm_smul, mul_pow, Real.norm_of_nonneg (tsum_nonneg hv)] at hCS
  have hV : A * ∑' j, w j ≤ ∑' j, v j := by
    rw [← tsum_mul_left]
    exact (hws.mul_left A).tsum_le_tsum hwv hvs
  rcases (tsum_nonneg hw).eq_or_lt with hW | hW
  · rw [← hW, zero_mul]
    exact hnn
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos hA 2)]
  refine le_of_mul_le_mul_left ?_ hW
  calc (∑' j, w j) * (A ^ 2 * ((∑' j, w j) * ‖(∑' j, v j)⁻¹ • ∑' j, v j • h j - m‖ ^ 2))
      = (A * ∑' j, w j) ^ 2 * ‖(∑' j, v j)⁻¹ • ∑' j, v j • h j - m‖ ^ 2 := by ring
    _ ≤ (∑' j, v j) ^ 2 * ‖(∑' j, v j)⁻¹ • ∑' j, v j • h j - m‖ ^ 2 := by gcongr
    _ ≤ _ := hCS.trans (mul_le_mul_of_nonneg_left (hys.tsum_le_tsum hyr hrh) hW.le)

end Normed

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {w : ι → ℝ} {h : ι → E}

/-- **Weighted least squares over the constants**, for summable weights `w ≥ 0`: the weighted mean
`(∑ w)⁻¹ • ∑ w • h` minimizes `∑ⱼ ‖hⱼ - g‖² wⱼ` over `g`. If `∑ ‖h‖² w` diverges, the sum is
infinite for every `g`. -/
theorem tsum_ofReal_norm_sub_mean_sq_mul_le_of_summable (hw : ∀ j, 0 ≤ w j)
    (hws : Summable w) (g : E) :
    ∑' j, ENNReal.ofReal (‖h j - (∑' j, w j)⁻¹ • ∑' j, w j • h j‖ ^ 2 * w j) ≤
      ∑' j, ENNReal.ofReal (‖h j - g‖ ^ 2 * w j) := by
  set m := (∑' j, w j)⁻¹ • ∑' j, w j • h j
  have hnn (z : E) (j : ι) : 0 ≤ ‖h j - z‖ ^ 2 * w j := mul_nonneg (sq_nonneg _) (hw j)
  by_cases hfin : ∑' j, ENNReal.ofReal (‖h j - g‖ ^ 2 * w j) = ∞
  · exact hfin ▸ le_top
  have hsg : Summable fun j ↦ ‖h j - g‖ ^ 2 * w j := by
    simpa only [ENNReal.toReal_ofReal (hnn g _)] using ENNReal.summable_toReal hfin
  have hsum (z : E) : Summable fun j ↦ ‖h j - z‖ ^ 2 * w j := by
    simpa only [sub_sub_sub_cancel_right] using
      hsg.norm_sub_sq_mul (b := fun _ ↦ z - g) (hws.mul_left _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (hnn m) (hsum m),
    ← ENNReal.ofReal_tsum_of_nonneg (hnn g) (hsum g)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- The cross terms sum to `0`, since `∑ w • (h - m) = 0`.
  have hcross : HasSum (fun j ↦ w j • (h j - m)) 0 :=
    hasSum_smul_sub_mean hw hws (hws.smul_of_summable_norm_sq_mul (by simpa using hsum 0))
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
    simpa only [sub_sub_cancel] using hwh.norm_sub_sq_mul hs
  exact hws ((summable_mul_left_iff (by simpa using hg)).1 hg2)

end TauCeti
