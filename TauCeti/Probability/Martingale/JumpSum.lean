/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.Probability.Martingale.Local.SquareIntegrable
public import TauCeti.Probability.Process.Jump.SqSum
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Martingale.Difference.Hilbert
import TauCeti.Probability.Process.Jump.Sum
import TauCeti.Topology.Order.LeftRight

/-!
# The sum of the squared jumps of a martingale

Let `M` be a martingale with values in a Hilbert space, indexed by a second countable linear order,
with right-continuous paths which have left values `M' s ω`. Bessel's inequality for the jumps of
`M` states that `E[∑ s ∈ (r, t], ‖M s - M' s‖²] ≤ E[‖M t - M r‖²]`
(`MeasureTheory.Martingale.lintegral_tsum_eNorm_sub_sq_le`). Hence, when the increments of `M` after
`r` are square integrable, almost surely the squared jumps of `M` are summable on every interval
`(r, t]` (`MeasureTheory.Martingale.ae_forall_tsum_eNorm_sub_sq_lt_top`). For a martingale bounded
in `L²` the same holds for the sum over all times after `r`
(`MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sub_sq_le` and
`MeasureTheory.Martingale.ae_tsum_Ioi_eNorm_sub_sq_lt_top`).

The sum of the squared jumps is not assumed to be measurable. Bounds on its tail follow from an
almost everywhere measurable upper bound which satisfies the same inequality
(`MeasureTheory.Martingale.exists_aemeasurable_tsum_eNorm_sub_sq_le` on `(r, t]` and
`MeasureTheory.Martingale.exists_aemeasurable_tsum_Ioi_eNorm_sub_sq_le` after `r`).

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one. With this
convention the statements have content on `ℕ`, where the jumps are the increments, as well as on
`ℝ≥0`. For càdlàg paths, the versions with Mathlib's `Function.leftLim`, which only sees the jumps
at times which are not isolated on the left, are
`MeasureTheory.Martingale.lintegral_tsum_eNorm_sub_leftLim_sq_le` and
`MeasureTheory.Martingale.ae_forall_tsum_eNorm_sub_leftLim_sq_lt_top`.

When the time set has a least element, the sum of all the squared jumps up to time `t` is the
process `MeasureTheory.jumpSqSum M`. The results above give
`E[jumpSqSum M t] ≤ E[‖M t - M ⊥‖²]` (`MeasureTheory.Martingale.lintegral_jumpSqSum_le`), a bound
uniform in time (`MeasureTheory.Martingale.lintegral_iSup_jumpSqSum_le`) and the almost sure
finiteness of the sums (`MeasureTheory.Martingale.ae_forall_jumpSqSum_lt_top`). When the time set is
moreover conditionally complete, `jumpSqSum M t` is almost everywhere measurable
(`MeasureTheory.aemeasurable_jumpSqSum`), and the real-valued sum `(jumpSqSum M t).toReal` is
integrable if `M t - M ⊥` is square integrable
(`MeasureTheory.Martingale.integrable_toReal_jumpSqSum`).

By localization, the sums of the squared jumps of a locally square-integrable martingale are also
almost surely finite at all times (`TauCeti.IsLocallySquareIntegrable.ae_forall_jumpSqSum_lt_top`).

## Provenance

`TauCeti.IsLocallySquareIntegrable.ae_forall_jumpSqSum_lt_top` has a prior formalization by Rémy
Degenne in brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: declaration
`IsLocallySquareIntegrable.ae_jumpSqSum_ne_top` in
`BrownianMotion/MartingaleStructure/QuadraticVariation.lean`. Both proofs localize; the one here
does so through `Locally.ae_of_ae`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory.Martingale

variable {ι Ω H : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}
  (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H] {M M' : ι → Ω → H} {r t : ι}

/-- If `y` is `x` or `z`, then `‖x - y‖ₑ ^ 2 ≤ ‖x - z‖ₑ ^ 2`. -/
private theorem eNorm_sub_sq_le_of_eq_or_eq {E : Type*} [SeminormedAddCommGroup E] {x y z : E}
    (h : y = x ∨ y = z) : ‖x - y‖ₑ ^ 2 ≤ ‖x - z‖ₑ ^ 2 := by
  rcases h with rfl | rfl <;> simp

include 𝕜

/-- A bound on the second moments of the increments from `r` over the times of `J` bounds the
integral of a measurable upper bound of the sum of the squared jumps. -/
private theorem exists_aemeasurable_tsum_le (hM : Martingale M ℱ P) {J S : Set ι} [J.OrdConnected]
    {C : ℝ≥0∞} (hr : IsLeast J r) (hSJ : S = J ∩ Ioi r)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) S)
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hC : ∀ s ∈ J, ∫⁻ ω, ‖M s ω - M r ω‖ₑ ^ 2 ∂P ≤ C) :
    ∃ g : Ω → ℝ≥0∞, AEMeasurable g P ∧ (∀ᵐ ω ∂P, ∑' s : S, ‖M s ω - M' s ω‖ₑ ^ 2 ≤ g ω) ∧
      ∫⁻ ω, g ω ∂P ≤ C := by
  have hsq (x y : H) : ‖y - x‖ₑ ^ 2 = edist x y ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, edist_comm, eDist_eq_eNorm_sub]
  have hcont' : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (M · ω) (J ∩ Ici s) s :=
    hcont.mono fun ω h s hs ↦
      (isRightContinuousOn_iff_continuousWithinAt_inter_Ici.1 h s hs).mono fun x hx ↦
        ⟨hSJ.ge ⟨hx.1, (hSJ.le hs).2.trans_le hx.2⟩, hx.2⟩
  simp_rw [hsq]
  refine hr.exists_aemeasurable_tsum_edist_rpow_le hSJ.le
    (fun s _ ↦ (hM.integrable s).aestronglyMeasurable) hcont' hM' fun N u hu huJ hu0 ↦ ?_
  simp_rw [← hsq]
  rw [hM.lintegral_sum_eNorm_sub_sq 𝕜 (hu.monotoneOn _), hu0]
  exact hC _ (huJ N)

/-- **A measurable bound on the sum of the squared jumps of a martingale.** Under the assumptions of
Bessel's inequality for the jumps (`MeasureTheory.Martingale.lintegral_tsum_eNorm_sub_sq_le`), the
sum of the squared jumps in `(r, t]` is almost surely at most an almost everywhere measurable
function, whose integral is at most the second moment of `M t - M r`. The sum itself need not be
measurable, so this is the form from which bounds on its tail follow. -/
theorem exists_aemeasurable_tsum_eNorm_sub_sq_le (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioc r t))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc r t, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∃ g : Ω → ℝ≥0∞, AEMeasurable g P ∧
      (∀ᵐ ω ∂P, ∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2 ≤ g ω) ∧
        ∫⁻ ω, g ω ∂P ≤ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P := by
  rcases le_or_gt r t with hrt | hrt
  · exact hM.exists_aemeasurable_tsum_le 𝕜 (isLeast_Icc hrt) (by grind) hcont hM' fun s hs ↦
      hM.lintegral_eNorm_sub_sq_mono 𝕜 le_rfl hs.1 hs.2
  · exact ⟨0, aemeasurable_const, by simp [Ioc_eq_empty hrt.not_gt], by simp⟩

/-- **A measurable bound on the sum of the squared jumps of a martingale**, over all times after
`r`. Under the assumptions of `MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sub_sq_le`, the sum
of the squared jumps after `r` is almost surely at most an almost everywhere measurable function,
whose integral is at most the supremum of the second moments of the increments `M t - M r`. -/
theorem exists_aemeasurable_tsum_Ioi_eNorm_sub_sq_le (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi r))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∃ g : Ω → ℝ≥0∞, AEMeasurable g P ∧
      (∀ᵐ ω ∂P, ∑' s : Ioi r, ‖M s ω - M' s ω‖ₑ ^ 2 ≤ g ω) ∧
        ∫⁻ ω, g ω ∂P ≤ ⨆ t ∈ Ici r, ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P :=
  hM.exists_aemeasurable_tsum_le 𝕜 isLeast_Ici (inter_eq_right.2 Ioi_subset_Ici_self).symm hcont hM'
    fun _ hs ↦ le_iSup₂ (f := fun t (_ : t ∈ Ici r) ↦ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P) _ hs

/-- **Bessel's inequality for the jumps of a martingale** (He–Wang–Yan, Theorem 6.22). Let `M` be a
martingale with values in a Hilbert space, whose paths are almost surely right-continuous on
`(r, t]` and have left values `M' s ω` at the times `s` of `(r, t]`. Then the expected sum of the
squared jumps of `M` in `(r, t]` is at most the second moment of `M t - M r`. -/
theorem lintegral_tsum_eNorm_sub_sq_le (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioc r t))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc r t, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∫⁻ ω, ∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P := by
  obtain ⟨g, -, hle, hg⟩ := hM.exists_aemeasurable_tsum_eNorm_sub_sq_le 𝕜 hcont hM'
  exact (lintegral_mono_ae hle).trans hg

/-- **The squared jumps of a martingale are summable.** Let `M` be a martingale with values in a
Hilbert space, whose increments from `r` are square integrable, and whose paths are almost surely
right-continuous on `(r, ∞)` and have left values `M' s ω` at the times `s` after `r`. Then almost
surely, for every `t`, the sum of the squared jumps of `M` in `(r, t]` is finite. -/
theorem ae_forall_tsum_eNorm_sub_sq_lt_top (hM : Martingale M ℱ P)
    (hM₂ : ∀ t, r ≤ t → MemLp (M t - M r) 2 P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi r))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∀ᵐ ω ∂P, ∀ t, ∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have : Countable D := hDc.to_subtype
  have hcof (t : ι) : ∃ d ∈ D, t ≤ d := by
    by_cases ht : 𝓝[>] t = ⊥
    · exact ⟨t, hiso t ht, le_rfl⟩
    · obtain ⟨d, hdt, hdD⟩ := hD.inter_open_nonempty (Ioi t) isOpen_Ioi
        (ne_empty_iff_nonempty.1 fun h ↦ ht (by rw [h, nhdsWithin_empty]))
      exact ⟨d, hdD, le_of_lt hdt⟩
  have hfin (t : ι) : ∀ᵐ ω ∂P, ∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
    rcases le_or_gt r t with hrt | hrt
    · obtain ⟨g, hgm, hle, hg⟩ := hM.exists_aemeasurable_tsum_eNorm_sub_sq_le 𝕜
        (hcont.mono fun ω h ↦ h.mono Ioc_subset_Ioi_self) (hM'.mono fun ω h s hs ↦ h s hs.1)
      have h₂ := hM₂ t hrt
      exact ae_lt_top_of_ae_le hgm hle (hg.trans_lt
        (h₂.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 h₂)).ne
    · simp [Ioc_eq_empty hrt.not_gt]
  filter_upwards [ae_all_iff.2 fun d : D ↦ hfin d] with ω hω t
  obtain ⟨d, hdD, hd⟩ := hcof t
  exact (tsum_mono_subtype (fun s ↦ ‖M s ω - M' s ω‖ₑ ^ 2) (Ioc_subset_Ioc_right hd)).trans_lt
    (hω ⟨d, hdD⟩)

/-- **Bessel's inequality for the jumps of a martingale**, over all times after `r`: the expected
sum of the squared jumps of `M` after `r` is at most the supremum of the second moments of the
increments `M t - M r`. The bound is finite when `M` is bounded in `L²`. -/
theorem lintegral_tsum_Ioi_eNorm_sub_sq_le (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi r))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∫⁻ ω, ∑' s : Ioi r, ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ⨆ t ∈ Ici r, ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P := by
  obtain ⟨g, -, hle, hg⟩ := hM.exists_aemeasurable_tsum_Ioi_eNorm_sub_sq_le 𝕜 hcont hM'
  exact (lintegral_mono_ae hle).trans hg

/-- If the second moments of the increments `M t - M r` are bounded, for instance if `M` is bounded
in `L²`, then almost surely the sum of the squared jumps of `M` over all times after `r` is
finite. -/
theorem ae_tsum_Ioi_eNorm_sub_sq_lt_top (hM : Martingale M ℱ P)
    (hbdd : ⨆ t ∈ Ici r, ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi r))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∀ᵐ ω ∂P, ∑' s : Ioi r, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
  obtain ⟨g, hgm, hle, hg⟩ := hM.exists_aemeasurable_tsum_Ioi_eNorm_sub_sq_le 𝕜 hcont hM'
  exact ae_lt_top_of_ae_le hgm hle (ne_top_of_le_ne_top hbdd hg)

/-- **Bessel's inequality for the jumps of a càdlàg martingale**, with left limits: the expected sum
of the squares `‖M s - M (s-)‖²` over `(r, t]` is at most the second moment of `M t - M r`. The
times isolated on the left do not contribute to the sum; see
`MeasureTheory.Martingale.lintegral_tsum_eNorm_sub_sq_le` for a statement which counts them. -/
theorem lintegral_tsum_eNorm_sub_leftLim_sq_le (hM : Martingale M ℱ P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    ∫⁻ ω, ∑' s : Ioc r t, ‖M s ω - leftLim (M · ω) s‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P := by
  obtain ⟨M', hM'⟩ :=
    TauCeti.exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag hcadlag
  refine (lintegral_mono_ae ?_).trans (hM.lintegral_tsum_eNorm_sub_sq_le 𝕜
    (hcadlag.mono fun ω h ↦ h.isRightContinuous.isRightContinuousOn)
    (hM'.mono fun ω h s _ ↦ h.1 s))
  filter_upwards [hM'] with ω h
  exact tsum_le_tsum fun s ↦ eNorm_sub_sq_le_of_eq_or_eq (h.2 s)

/-- For a càdlàg martingale with values in a Hilbert space whose increments from `r` are square
integrable, almost surely the sum of the squares `‖M s - M (s-)‖²` over `(r, t]` is finite for
every `t`. -/
theorem ae_forall_tsum_eNorm_sub_leftLim_sq_lt_top (hM : Martingale M ℱ P)
    (hM₂ : ∀ t, r ≤ t → MemLp (M t - M r) 2 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ∑' s : Ioc r t, ‖M s ω - leftLim (M · ω) s‖ₑ ^ 2 < ∞ := by
  obtain ⟨M', hM'⟩ :=
    TauCeti.exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag hcadlag
  filter_upwards [hM', hM.ae_forall_tsum_eNorm_sub_sq_lt_top 𝕜 hM₂
    (hcadlag.mono fun ω h ↦ h.isRightContinuous.isRightContinuousOn)
    (hM'.mono fun ω h s _ ↦ h.1 s)] with ω h hω t
  exact (tsum_le_tsum fun s : Ioc r t ↦ eNorm_sub_sq_le_of_eq_or_eq (h.2 s)).trans_lt (hω t)

/-! ### The process of the sums of the squared jumps -/

section JumpSqSum

variable [OrderBot ι]

/-- **Bessel's inequality for the jumps of a càdlàg martingale** (He–Wang–Yan, Theorem 6.22): the
expected sum of the squared jumps up to time `t` is at most the second moment of `M t - M ⊥`. -/
theorem lintegral_jumpSqSum_le (hM : Martingale M ℱ P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω))
    (t : ι) : ∫⁻ ω, jumpSqSum M t ω ∂P ≤ ∫⁻ ω, ‖M t ω - M ⊥ ω‖ₑ ^ 2 ∂P := by
  simp only [jumpSqSum_eq_tsum_Ioc]
  exact hM.lintegral_tsum_eNorm_sub_sq_le 𝕜
    (hcadlag.mono fun _ h ↦ h.isRightContinuous.isRightContinuousOn)
    (hcadlag.mono fun _ h s _ ↦ tendsto_coe_Iio_leftLimProcess (h.tendsto_nhdsLT s))

/-- **Bessel's inequality for the jumps of a càdlàg martingale**, over all times: the expected
supremum in time of the sum of the squared jumps is at most the supremum of the second moments of
the increments `M t - M ⊥`. The bound is finite when `M` is bounded in `L²`. -/
theorem lintegral_iSup_jumpSqSum_le (hM : Martingale M ℱ P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    ∫⁻ ω, ⨆ t, jumpSqSum M t ω ∂P ≤ ⨆ t, ∫⁻ ω, ‖M t ω - M ⊥ ω‖ₑ ^ 2 ∂P := by
  have h := hM.lintegral_tsum_Ioi_eNorm_sub_sq_le 𝕜 (r := ⊥)
    (hcadlag.mono fun _ h ↦ h.isRightContinuous.isRightContinuousOn)
    (hcadlag.mono fun _ h s _ ↦ tendsto_coe_Iio_leftLimProcess (h.tendsto_nhdsLT s))
  simp only [Ici_bot, mem_univ, iSup_pos] at h
  refine (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_).trans h
  rw [jumpSqSum_eq_tsum_Ioc]
  exact tsum_mono_subtype (fun s ↦ ‖M s ω - leftLimProcess M s ω‖ₑ ^ 2) Ioc_subset_Ioi_self

/-- For a càdlàg martingale with values in a Hilbert space whose increments from the initial time
are square integrable, almost surely the sum of the squared jumps up to time `t` is finite for
every `t`. -/
theorem ae_forall_jumpSqSum_lt_top (hM : Martingale M ℱ P) (hM₂ : ∀ t, MemLp (M t - M ⊥) 2 P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω)) : ∀ᵐ ω ∂P, ∀ t, jumpSqSum M t ω < ∞ := by
  simp only [jumpSqSum_eq_tsum_Ioc]
  exact hM.ae_forall_tsum_eNorm_sub_sq_lt_top 𝕜 (fun t _ ↦ hM₂ t)
    (hcadlag.mono fun _ h ↦ h.isRightContinuous.isRightContinuousOn)
    (hcadlag.mono fun _ h s _ ↦ tendsto_coe_Iio_leftLimProcess (h.tendsto_nhdsLT s))

/-- For a càdlàg martingale with values in a Hilbert space, the sum of the squared jumps up to time
`t` is integrable if `M t - M ⊥` is square integrable. -/
theorem integrable_toReal_jumpSqSum {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {ℱ : Filtration ι mΩ}
    {M : ι → Ω → H} {t : ι} (hM : Martingale M ℱ P) (hM₂ : MemLp (M t - M ⊥) 2 P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    Integrable (fun ω ↦ (jumpSqSum M t ω).toReal) P :=
  integrable_toReal_of_lintegral_ne_top
    (aemeasurable_jumpSqSum (fun s ↦ (hM.stronglyMeasurable s).mono (ℱ.le s)) hcadlag t)
    ((hM.lintegral_jumpSqSum_le 𝕜 hcadlag t).trans_lt
      (hM₂.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 hM₂)).ne

end JumpSqSum

end MeasureTheory.Martingale

open MeasureTheory ProbabilityTheory

namespace TauCeti.IsLocallySquareIntegrable

variable {ι Ω H : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}
  (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H] {M : ι → Ω → H}

include 𝕜

/-- For a locally square-integrable martingale with values in a Hilbert space, almost surely the sum
of the squared jumps up to time `t` is finite for every `t`. -/
theorem ae_forall_jumpSqSum_lt_top (hM : IsLocallySquareIntegrable M ℱ P) :
    ∀ᵐ ω ∂P, ∀ t, jumpSqSum M t ω < ∞ := by
  have hcongr (N : ι → Ω → H) (ω : Ω) (t : ι) :
      jumpSqSum (fun s (_ : Unit) ↦ N s ω) t () = jumpSqSum N t ω :=
    jumpSqSum_congr (X := fun s (_ : Unit) ↦ N s ω) (Y := N) (ω := ()) (ω' := ω) fun _ _ ↦ rfl
  have h : ProbabilityTheory.Locally
      (fun N : ι → Ω → H ↦ ∀ᵐ ω ∂P, ∀ t, jumpSqSum (fun s (_ : Unit) ↦ N s ω) t () < ∞) ℱ M P :=
    (isLocallySquareIntegrable_iff.1 hM).mono fun N hN ↦ by
      simp only [hcongr]
      exact hN.martingale.ae_forall_jumpSqSum_lt_top 𝕜
        (fun t ↦ (hN.memLp_two t).sub (hN.memLp_two ⊥)) (ae_of_all _ hN.isCadlag)
  simpa only [hcongr] using h.ae_of_ae (p := fun f t ↦ jumpSqSum (fun s (_ : Unit) ↦ f s) t () < ∞)
    fun k ↦ ⟨k, fun f g hfg hf ↦
      (jumpSqSum_congr (Y := fun s (_ : Unit) ↦ g s) fun _ hs ↦ hfg hs).symm.trans_lt hf⟩

end TauCeti.IsLocallySquareIntegrable
