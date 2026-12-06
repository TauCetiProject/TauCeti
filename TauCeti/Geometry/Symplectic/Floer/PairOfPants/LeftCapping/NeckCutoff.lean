/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Domain

/-!
# A cutoff along a neck of the recentred output end

The estimates of the formal adjoint along a map pre-glued at the output end recentred at a point
`c` cut a covector field into a near and a far piece by a cutoff that is a function of the
longitudinal coordinate `s` of the recentred output end (`TauCeti.Floer.cappedEndCoord c false`),
rising from `0` to `1` on a neck `[a, b]`. This file defines that cutoff,
`TauCeti.Floer.cappedNeckCutoff c a b`, and records its properties, in the namespace
`TauCeti.Floer`:

* it takes values in `[0, 1]`, vanishes near every point where `s < a` (including the recentred
  centre `c` itself, for `a ≥ 0`), and is `1` near every point where `s > b`
  (`TauCeti.Floer.cappedNeckCutoff_eventuallyEq_zero`,
  `TauCeti.Floer.cappedNeckCutoff_eventuallyEq_one`);
* it is smooth for `a > 0` (`TauCeti.Floer.contDiff_cappedNeckCutoff`), and its derivative vanishes
  off the image of the neck `[a, b] × [0, 1)` under the chart of the recentred end
  (`TauCeti.Floer.fderiv_cappedNeckCutoff_eq_zero_of_notMem_image`), in which it is a function of
  `s` alone (`TauCeti.Floer.cappedNeckCutoff_comp_cappedEndChart`);
* the two pieces `f η` and `(1 - f) η` of a field `η` are supported beyond the height `a` and up to
  the height `b` of the recentred end
  (`TauCeti.Floer.tsupport_cappedNeckCutoff_smul_subset`,
  `TauCeti.Floer.tsupport_one_sub_cappedNeckCutoff_smul_subset`).

The cutoff serves both on the input-exchange family on `ℂ ∖ {0, 1}` and on the capped family on
`ℂ ∖ {1}`; on the former, the neck sits one unit further out, as `[a + 1, b + 1]`.
-/

public section

open Filter Function Set TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti.Floer

variable {c : ℝ}

/-- The cutoff `ψ((s - a) / (b - a))` of the output end recentred at `c`, for the smooth transition
function `ψ` and the longitudinal coordinate `s` of the recentred end: it is `0` where `s ≤ a` and
`1` where `s ≥ b`. Read in the chart of the recentred end it is a function of `s` alone, rising on
the neck `[a, b]`. -/
noncomputable def cappedNeckCutoff (c a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((cappedEndCoord c false z - a) / (b - a))

/-- The cutoff takes values in `[0, 1]`. -/
theorem cappedNeckCutoff_mem_Icc (c a b : ℝ) (z : ℝ × ℝ) :
    cappedNeckCutoff c a b z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff vanishes near every point below the height `a ≥ 0` of the recentred end, including
the recentred centre, near which the longitudinal coordinate is at most `0`. -/
theorem cappedNeckCutoff_eventuallyEq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {z : ℝ × ℝ} (hz : cappedEndCoord c false z < a) :
    cappedNeckCutoff c a b =ᶠ[𝓝 z] 0 := by
  have h0 {w : ℝ × ℝ} (hw : cappedEndCoord c false w ≤ a) : cappedNeckCutoff c a b w = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · -- Near the recentred centre `c` the coordinate is at most `0`.
    have hn : ‖Complex.equivRealProdCLM.symm z - c‖ < 2 := by
      rw [hzc, sub_self, norm_zero]
      norm_num
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun w : ℝ × ℝ ↦
      ‖Complex.equivRealProdCLM.symm w - c‖) continuous_const).mem_nhds hn] with w hw
    exact h0 ((cappedEndCoord_false_le le_rfl (by simpa using hw.le)).trans ha)
  · filter_upwards [(contDiffAt_cappedEndCoord_false (n := 0) hzc).continuousAt.eventually
      (Iio_mem_nhds hz)] with w hw
    exact h0 (mem_Iio.1 hw).le

/-- The cutoff is `1` near every point beyond the height `b ≥ 0` of the recentred end. -/
theorem cappedNeckCutoff_eventuallyEq_one {a b : ℝ} (hb : 0 ≤ b) (hab : a < b)
    {z : ℝ × ℝ} (hz : b < cappedEndCoord c false z) :
    cappedNeckCutoff c a b =ᶠ[𝓝 z] 1 := by
  have hzc : Complex.equivRealProdCLM.symm z ≠ c := sub_ne_zero.1 (norm_pos_iff.1
    (zero_lt_two.trans (two_lt_norm_sub_of_pos_fst_positiveEndCoord_inf_sub
      (by rw [← cappedEndCoord_false]; linarith))))
  filter_upwards [(contDiffAt_cappedEndCoord_false (n := 0) hzc).continuousAt.eventually
    (Ioi_mem_nhds hz)] with w hw
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2
    (by linarith [mem_Ioi.1 hw]))

/-- Away from the recentred centre `c`, the derivative of the cutoff is the derivative of the
smooth transition function times the derivative of `(s - a) / (b - a)`. -/
theorem hasFDerivAt_cappedNeckCutoff (c a b : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c) :
    HasFDerivAt (cappedNeckCutoff c a b)
      (deriv Real.smoothTransition ((cappedEndCoord c false z - a) / (b - a)) •
        (b - a)⁻¹ • fderiv ℝ (cappedEndCoord c false) z) z := by
  have hs := ((contDiffAt_cappedEndCoord_false (n := 1) hz).differentiableAt
    one_ne_zero).hasFDerivAt
  convert ((hs.sub_const a).mul_const (b - a)⁻¹).smoothTransition using 1
  · funext y
    simp only [cappedNeckCutoff, div_eq_mul_inv]
  · simp only [div_eq_mul_inv]

/-- The cutoff is smooth, for a neck `[a, b]` with `a > 0`. -/
theorem contDiff_cappedNeckCutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) {n : ℕ∞} :
    ContDiff ℝ n (cappedNeckCutoff c a b) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · have hz := cappedEndCoord_false_le (c := c) le_rfl (z := z) (by simp [hzc])
    exact contDiffAt_const.congr_of_eventuallyEq
      (cappedNeckCutoff_eventuallyEq_zero ha.le hab (by linarith))
  · exact Real.smoothTransition.contDiff.contDiffAt.comp z
      (((contDiffAt_cappedEndCoord_false hzc).sub contDiffAt_const).div_const _)

/-- Off the neck `a < s < b` of the recentred end, the cutoff has derivative zero, for `a > 0`. -/
theorem fderiv_cappedNeckCutoff_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℝ × ℝ} (h : cappedEndCoord c false z ∉ Ioo a b) :
    fderiv ℝ (cappedNeckCutoff c a b) z = 0 := by
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · have hz := cappedEndCoord_false_le (c := c) le_rfl (z := z) (by simp [hzc])
    rw [(cappedNeckCutoff_eventuallyEq_zero ha.le hab (by linarith)).fderiv_eq]
    exact fderiv_const_apply 0
  rw [(hasFDerivAt_cappedNeckCutoff c a b hzc).fderiv]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [Real.smoothTransition.deriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  · rw [Real.smoothTransition.deriv_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (by linarith)), zero_smul]

/-- The cutoff read in the chart of the recentred end is a function of `s` alone. -/
theorem cappedNeckCutoff_comp_cappedEndChart (c a b : ℝ) :
    cappedNeckCutoff c a b ∘ cappedEndChart c false =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)) := by
  funext ζ
  rw [comp_apply, cappedNeckCutoff, cappedEndCoord_cappedEndChart]

/-- Off the image under the chart of the recentred end of the neck `[a, b] × [0, 1)`, the cutoff
has derivative zero, for `a > 0`. -/
theorem fderiv_cappedNeckCutoff_eq_zero_of_notMem_image {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {z : ℝ × ℝ} (hz : z ∉ cappedEndChart c false '' (Icc a b ×ˢ Ico 0 1)) :
    fderiv ℝ (cappedNeckCutoff c a b) z = 0 := by
  refine fderiv_cappedNeckCutoff_eq_zero ha hab fun h ↦ ?_
  rw [cappedEndCoord_false] at h
  have hc := inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (w := Complex.equivRealProdCLM.symm (z - (c, 0)))
    (by rw [← fst_positiveEndCoord]; linarith [h.1])
  refine hz ⟨endBandCoord inf (z - (c, 0)), ⟨?_, (endBandCoord_mem inf (z - (c, 0))).2⟩, ?_⟩
  · simp only [endBandCoord_apply, mem_Icc]
    exact ⟨h.1.le, h.2.le⟩
  · rw [cappedEndChart_false]
    simp only [positiveEndChart_endBandCoord inf hc, sub_add_cancel]

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- For a field `η` supported in `S`, the far piece `f η` cut off by the cutoff `f` is supported in
`S` beyond the height `a ≥ 0` of the recentred end. -/
theorem tsupport_cappedNeckCutoff_smul_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {S : Set (ℝ × ℝ)} {η : ℝ × ℝ → M} (hηS : tsupport η ⊆ S) :
    tsupport (fun z ↦ cappedNeckCutoff c a b z • η z) ⊆
      {z | z ∈ S ∧ a ≤ cappedEndCoord c false z} := by
  intro z hz
  refine ⟨hηS (tsupport_smul_subset_right _ _ hz), le_of_not_gt fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [cappedNeckCutoff_eventuallyEq_zero ha hab h] with y hy
  simp [hy]

/-- For a field `η` supported in `S`, the near piece `(1 - f) η` cut off by the cutoff `f` is
supported in `S` up to the height `b ≥ 0` of the recentred end. -/
theorem tsupport_one_sub_cappedNeckCutoff_smul_subset {a b : ℝ} (hb : 0 ≤ b) (hab : a < b)
    {S : Set (ℝ × ℝ)} {η : ℝ × ℝ → M} (hηS : tsupport η ⊆ S) :
    tsupport (fun z ↦ (1 - cappedNeckCutoff c a b z) • η z) ⊆
      {z | z ∈ S ∧ cappedEndCoord c false z ≤ b} := by
  intro z hz
  refine ⟨hηS (tsupport_smul_subset_right _ _ hz), le_of_not_gt fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [cappedNeckCutoff_eventuallyEq_one hb hab h] with y hy
  simp [hy]

end TauCeti.Floer
