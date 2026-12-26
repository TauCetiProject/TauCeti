/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.Difference.Hilbert
import TauCeti.Probability.Process.JumpSum
import TauCeti.Topology.Order.Cadlag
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
`MeasureTheory.Martingale.ae_tsum_Ioi_eNorm_sub_sq_lt_top`). If the paths are almost
surely càdlàg and `M t - M r` is square integrable, the sum of the squared jumps on `(r, t]` is
integrable (`MeasureTheory.Martingale.integrable_toReal_tsum_eNorm_sub_sq`). When all the paths are
càdlàg it is known at time `t` (`MeasureTheory.StronglyAdapted.adapted_tsum_eNorm_sub_sq`).

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one. With this
convention the statements have content on `ℕ`, where the jumps are the increments, as well as on
`ℝ≥0`. For càdlàg paths, the versions with Mathlib's `Function.leftLim`, which only sees the jumps
at times which are not isolated on the left, are
`MeasureTheory.Martingale.lintegral_tsum_eNorm_sub_leftLim_sq_le` and
`MeasureTheory.Martingale.ae_forall_tsum_eNorm_sub_leftLim_sq_lt_top`.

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
expected sum of the squared jumps, which is almost surely finite when the bound is. -/
private theorem lintegral_le_and_ae_lt_top (hM : Martingale M ℱ P) {J S : Set ι} [J.OrdConnected]
    {C : ℝ≥0∞} (hr : IsLeast J r) (hSJ : S = J ∩ Ioi r)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) S)
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hC : ∀ s ∈ J, ∫⁻ ω, ‖M s ω - M r ω‖ₑ ^ 2 ∂P ≤ C) :
    ∫⁻ ω, ∑' s : S, ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤ C ∧
      (C ≠ ∞ → ∀ᵐ ω ∂P, ∑' s : S, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞) := by
  have hsq (x y : H) : ‖y - x‖ₑ ^ 2 = edist x y ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, edist_comm, eDist_eq_eNorm_sub]
  have hmeas (s : ι) (_ : s ∈ J) := (hM.integrable s).aestronglyMeasurable
  have hcont' : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (M · ω) (J ∩ Ici s) s :=
    hcont.mono fun ω h s hs ↦
      (isRightContinuousOn_iff_continuousWithinAt_inter_Ici.1 h s hs).mono fun x hx ↦
        ⟨hSJ.ge ⟨hx.1, (hSJ.le hs).2.trans_le hx.2⟩, hx.2⟩
  have hgrid (N : ℕ) (u : ℕ → ι) (hu : Monotone u) (huJ : ∀ i, u i ∈ J) (hu0 : u 0 = r) :
      ∫⁻ ω, ∑ i ∈ Finset.range N, edist (M (u i) ω) (M (u (i + 1)) ω) ^ (2 : ℝ) ∂P ≤ C := by
    simp_rw [← hsq]
    rw [hM.lintegral_sum_eNorm_sub_sq 𝕜 (hu.monotoneOn _), hu0]
    exact hC _ (huJ N)
  simp_rw [hsq]
  exact ⟨hr.lintegral_tsum_edist_rpow_le hSJ.le hmeas hcont' hM' hgrid,
    hr.ae_tsum_edist_rpow_lt_top hSJ.le hmeas hcont' hM' hgrid⟩

/-- **Bessel's inequality for the jumps of a martingale** (He–Wang–Yan, Theorem 6.22). Let `M` be a
martingale with values in a Hilbert space, whose paths are almost surely right-continuous on
`(r, t]` and have left values `M' s ω` at the times `s` of `(r, t]`. Then the expected sum of the
squared jumps of `M` in `(r, t]` is at most the second moment of `M t - M r`. -/
theorem lintegral_tsum_eNorm_sub_sq_le (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioc r t))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc r t, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∫⁻ ω, ∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P := by
  rcases le_or_gt r t with hrt | hrt
  · exact (hM.lintegral_le_and_ae_lt_top 𝕜 (isLeast_Icc hrt) (by grind) hcont hM' fun s hs ↦
      hM.lintegral_eNorm_sub_sq_mono 𝕜 le_rfl hs.1 hs.2).1
  · simp [Ioc_eq_empty hrt.not_gt]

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
    · refine (hM.lintegral_le_and_ae_lt_top 𝕜 (isLeast_Icc hrt) (by grind)
        (hcont.mono fun ω h ↦ h.mono Ioc_subset_Ioi_self)
        (hM'.mono fun ω h s hs ↦ h s hs.1)
        fun s hs ↦ hM.lintegral_eNorm_sub_sq_mono 𝕜 le_rfl hs.1 hs.2).2 ?_
      have h₂ := hM₂ t hrt
      exact (h₂.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 h₂).ne
    · simp [Ioc_eq_empty hrt.not_gt]
  filter_upwards [ae_all_iff.2 fun d : D ↦ hfin d] with ω hω t
  obtain ⟨d, hdD, hd⟩ := hcof t
  exact (tsum_mono_subtype (fun s ↦ ‖M s ω - M' s ω‖ₑ ^ 2) (Ioc_subset_Ioc_right hd)).trans_lt
    (hω ⟨d, hdD⟩)

/-- **The sum of the squared jumps of a martingale is integrable.** Let `M` be a martingale with
values in a Hilbert space, whose paths are almost surely càdlàg with left values `M' s ω` at the
times `s` of `(r, t]`, and such that `M t - M r` is square integrable. Then the sum of the squared
jumps of `M` in `(r, t]` is integrable. When these path properties hold for every `ω`, it is known
at time `t`, see `MeasureTheory.StronglyAdapted.adapted_tsum_eNorm_sub_sq`. -/
theorem integrable_toReal_tsum_eNorm_sub_sq {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {ℱ : Filtration ι mΩ}
    {M M' : ι → Ω → H} {r t : ι} (hM : Martingale M ℱ P) (hM₂ : MemLp (M t - M r) 2 P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (M · ω))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc r t, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    Integrable (fun ω ↦ (∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2).toReal) P := by
  refine integrable_toReal_of_lintegral_ne_top ?_ ((hM.lintegral_tsum_eNorm_sub_sq_le 𝕜
    (hc.mono fun ω h ↦ h.isRightContinuous.isRightContinuousOn) hM').trans_lt
    (hM₂.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 hM₂)).ne
  -- For measurability, replace `M` by `0` outside a measurable almost sure set `A` of good paths.
  obtain ⟨A, hAP, hA, hgood⟩ := (hc.and hM').exists_measurable_mem
  let N (s : ι) : Ω → H := A.indicator (M s)
  have hN (s : ι) : StronglyMeasurable (N s) :=
    ((hM.stronglyMeasurable s).mono (ℱ.le s)).indicator hA
  have hNc (ω : Ω) : IsCadlag (N · ω) := by
    by_cases hω : ω ∈ A
    · simpa [N, hω] using (hgood ω hω).1
    · simp [N, hω]
  choose N' hN' using fun ω ↦ (hNc ω).exists_forall_tendsto_coe_Iio_atTop
  have hmeas : Measurable fun ω ↦ ∑' s : Ioc r t, ‖N s ω - N' ω s‖ₑ ^ 2 :=
    StronglyAdapted.adapted_tsum_eNorm_sub_sq (ℱ := Filtration.const ι mΩ le_rfl)
      (X' := fun s ω ↦ N' ω s) hN hNc (fun ω s _ ↦ (hN' ω).1 s) t
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hAP] with ω hω
  refine tsum_congr fun s ↦ ?_
  have : Nonempty (Iio (s : ι)) := ⟨r, s.property.1⟩
  have hNM (x : ι) : N x ω = M x ω := indicator_of_mem hω _
  have hlim := (hN' ω).1 s
  simp only [hNM] at hlim ⊢
  rw [tendsto_nhds_unique hlim ((hgood ω hω).2 s s.property)]

/-- **Bessel's inequality for the jumps of a martingale**, over all times after `r`: the expected
sum of the squared jumps of `M` after `r` is at most the supremum of the second moments of the
increments `M t - M r`. The bound is finite when `M` is bounded in `L²`. -/
theorem lintegral_tsum_Ioi_eNorm_sub_sq_le (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi r))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∫⁻ ω, ∑' s : Ioi r, ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ⨆ t ∈ Ici r, ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P :=
  (hM.lintegral_le_and_ae_lt_top 𝕜 isLeast_Ici (inter_eq_right.2 Ioi_subset_Ici_self).symm hcont hM'
    fun _ hs ↦ le_iSup₂ (f := fun t (_ : t ∈ Ici r) ↦ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P) _ hs).1

/-- If the second moments of the increments `M t - M r` are bounded, for instance if `M` is bounded
in `L²`, then almost surely the sum of the squared jumps of `M` over all times after `r` is
finite. -/
theorem ae_tsum_Ioi_eNorm_sub_sq_lt_top (hM : Martingale M ℱ P)
    (hbdd : ⨆ t ∈ Ici r, ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi r))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∀ᵐ ω ∂P, ∑' s : Ioi r, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ :=
  (hM.lintegral_le_and_ae_lt_top 𝕜 isLeast_Ici (inter_eq_right.2 Ioi_subset_Ici_self).symm hcont hM'
    fun _ hs ↦ le_iSup₂ (f := fun t (_ : t ∈ Ici r) ↦ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P) _ hs).2 hbdd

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

end MeasureTheory.Martingale
