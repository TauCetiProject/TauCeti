/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Probability.Martingale.Difference.Hilbert
import TauCeti.Probability.Process.JumpSum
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

variable {ι Ω H : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration P ℱ] (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H] {M M' : ι → Ω → H} {r t : ι}

include 𝕜

/-- The second moment of the increment from `r` is nondecreasing in the final time. -/
private theorem lintegral_eNorm_sub_sq_mono (hM : Martingale M ℱ P) {s : ι} (hrs : r ≤ s)
    (hst : s ≤ t) :
    ∫⁻ ω, ‖M s ω - M r ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P := by
  let τ : ℕ → ι := fun i ↦ if i = 0 then r else if i = 1 then s else t
  have hτ : Monotone τ := monotone_nat_of_le_succ fun i ↦ by
    rcases i with _ | _ | i <;> simp [τ, hrs, hst]
  have h := hM.lintegral_sum_eNorm_sub_sq 𝕜 hτ 2
  simp only [τ] at h
  simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false, ite_true] at h
  rw [← h]
  refine lintegral_mono fun ω ↦ ?_
  simp [Finset.sum_range_succ]

variable [TopologicalSpace ι] [OrderTopology ι]

omit [SigmaFiniteFiltration P ℱ] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H] in
omit 𝕜 [RCLike 𝕜] in
/-- A càdlàg path has a left value at every time which is not minimal, with the convention that the
left value at a time with a predecessor is the value there. It is the left limit unless `s` is
isolated on the left, when Mathlib's `Function.leftLim` is the value at `s`. -/
private theorem exists_leftValue {f : ι → H} (hf : IsCadlag f) :
    ∃ f' : ι → H, (∀ s, ¬ IsMin s → Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) ∧
      ∀ s, ‖f s - f.leftLim s‖ₑ ≤ ‖f s - f' s‖ₑ := by
  suffices ∀ s, ∃ y, (¬ IsMin s → Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y)) ∧
      ‖f s - f.leftLim s‖ₑ ≤ ‖f s - y‖ₑ by
    choose f' h using this
    exact ⟨f', fun s ↦ (h s).1, fun s ↦ (h s).2⟩
  intro s
  rcases eq_or_neBot (𝓝[<] s) with hs | hs
  · have hlim : ‖f s - f.leftLim s‖ₑ = 0 := by simp [leftLim_eq_of_eq_bot f hs]
    rcases nhdsLT_eq_bot_iff.1 hs with hbot | ⟨x, hx⟩
    · exact ⟨f s, fun h ↦ (h hbot.isMin).elim, by simp [hlim]⟩
    · refine ⟨f x, fun _ ↦ tendsto_const_nhds.congr' ?_, by simp [hlim]⟩
      filter_upwards [eventually_ge_atTop (⟨x, hx.lt⟩ : Iio s)] with y hy
      exact congrArg f (le_antisymm (Subtype.coe_le_coe.2 hy) (hx.le_of_lt y.property))
  · refine ⟨f.leftLim s, fun _ ↦ (hf.tendsto_nhdsLT_leftLim s).comp ?_, le_rfl⟩
    have hpre : Order.IsSuccPrelimit s := fun x hx ↦
      hs.ne (nhdsLT_eq_bot_iff.2 (Or.inr ⟨x, hx⟩))
    exact (map_coe_Iio_atTop s hpre).le

variable [SecondCountableTopology ι]

/-- A bound on the second moments of the increments from `r` over the times of `J` bounds the
expected sum of the squared jumps, which is almost surely finite when the bound is. -/
private theorem lintegral_le_and_ae_lt_top (hM : Martingale M ℱ P) {J S : Set ι} [J.OrdConnected]
    {C : ℝ≥0∞} (hr : IsLeast J r) (hSJ : S ⊆ J ∩ Ioi r) (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hC : ∀ s ∈ J, ∫⁻ ω, ‖M s ω - M r ω‖ₑ ^ 2 ∂P ≤ C) :
    ∫⁻ ω, ∑' s : S, ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤ C ∧
      (C ≠ ∞ → ∀ᵐ ω ∂P, ∑' s : S, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞) := by
  have hsq (x y : H) : ‖y - x‖ₑ ^ 2 = edist x y ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, edist_comm, eDist_eq_eNorm_sub]
  have hmeas (s : ι) (_ : s ∈ J) := (hM.integrable s).aestronglyMeasurable
  have hcont' : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (M · ω) (J ∩ Ici s) s :=
    hcont.mono fun ω h s _ ↦ (continuousWithinAt_Ioi_iff_Ici.1 (h s)).mono inter_subset_right
  have hgrid (N : ℕ) (u : ℕ → ι) (hu : Monotone u) (huJ : ∀ i, u i ∈ J) (hu0 : u 0 = r) :
      ∫⁻ ω, ∑ i ∈ Finset.range N, edist (M (u i) ω) (M (u (i + 1)) ω) ^ (2 : ℝ) ∂P ≤ C := by
    simp_rw [← hsq]
    rw [hM.lintegral_sum_eNorm_sub_sq 𝕜 hu N, hu0]
    exact hC _ (huJ N)
  simp_rw [hsq]
  exact ⟨TauCeti.lintegral_tsum_edist_rpow_le hr hSJ hmeas hcont' hM' hgrid,
    TauCeti.ae_tsum_edist_rpow_lt_top hr hSJ hmeas hcont' hM' hgrid⟩

/-- **Bessel's inequality for the jumps of a martingale** (He–Wang–Yan, Theorem 6.22). Let `M` be a
martingale with values in a Hilbert space, with almost surely right-continuous paths which have left
values `M' s ω` at the times `s` of `(r, t]`. Then the expected sum of the squared jumps of `M` in
`(r, t]` is at most the second moment of `M t - M r`. -/
theorem lintegral_tsum_eNorm_sub_sq_le (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc r t, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∫⁻ ω, ∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P := by
  rcases le_or_gt r t with hrt | hrt
  · exact (hM.lintegral_le_and_ae_lt_top 𝕜 (isLeast_Icc hrt)
      (fun s hs ↦ ⟨Ioc_subset_Icc_self hs, hs.1⟩) hcont hM' fun s hs ↦
        hM.lintegral_eNorm_sub_sq_mono 𝕜 hs.1 hs.2).1
  · simp [Ioc_eq_empty hrt.not_gt]

/-- **The squared jumps of a martingale are summable.** Let `M` be a martingale with values in a
Hilbert space, whose increments from `r` are square integrable, with almost surely right-continuous
paths which have left values `M' s ω` at the times `s` after `r`. Then almost surely, for every `t`,
the sum of the squared jumps of `M` in `(r, t]` is finite. -/
theorem ae_forall_tsum_eNorm_sub_sq_lt_top (hM : Martingale M ℱ P)
    (hM₂ : ∀ t, r ≤ t → MemLp (M t - M r) 2 P) (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∀ᵐ ω ∂P, ∀ t, ∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
  have : Nonempty ι := ⟨r⟩
  obtain ⟨d, -, hd⟩ := TopologicalSpace.exists_denseRange_isCofinal (ι := ι)
  have hfin (t : ι) : ∀ᵐ ω ∂P, ∑' s : Ioc r t, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
    rcases le_or_gt r t with hrt | hrt
    · refine (hM.lintegral_le_and_ae_lt_top 𝕜 (isLeast_Icc hrt)
        (fun s hs ↦ ⟨Ioc_subset_Icc_self hs, hs.1⟩) hcont (hM'.mono fun ω h s hs ↦ h s hs.1)
        fun s hs ↦ hM.lintegral_eNorm_sub_sq_mono 𝕜 hs.1 hs.2).2 ?_
      have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
        (hM₂ t hrt).aestronglyMeasurable
      simp only [Pi.sub_apply, NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at h
      exact h ▸ ENNReal.pow_ne_top (hM₂ t hrt).eLpNorm_ne_top
    · simp [Ioc_eq_empty hrt.not_gt]
  filter_upwards [ae_all_iff.2 fun n ↦ hfin (d n)] with ω hω t
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hd t
  exact (tsum_mono_subtype (fun s ↦ ‖M s ω - M' s ω‖ₑ ^ 2) (Ioc_subset_Ioc_right hn)).trans_lt
    (hω n)

/-- **Bessel's inequality for the jumps of a martingale**, over all times after `r`: the expected
sum of the squared jumps of `M` after `r` is at most the supremum of the second moments of the
increments `M t - M r`. The bound is finite when `M` is bounded in `L²`. -/
theorem lintegral_tsum_Ioi_eNorm_sub_sq_le (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∫⁻ ω, ∑' s : Ioi r, ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ⨆ t ∈ Ici r, ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P :=
  (hM.lintegral_le_and_ae_lt_top 𝕜 isLeast_Ici (fun _ hs ↦ ⟨(mem_Ioi.1 hs).le, hs⟩) hcont hM'
    fun _ hs ↦ le_iSup₂ (f := fun t (_ : t ∈ Ici r) ↦ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P) _ hs).1

/-- If the second moments of the increments `M t - M r` are bounded, for instance if `M` is bounded
in `L²`, then almost surely the sum of the squared jumps of `M` over all times after `r` is
finite. -/
theorem ae_tsum_Ioi_eNorm_sub_sq_lt_top (hM : Martingale M ℱ P)
    (hbdd : ⨆ t ∈ Ici r, ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) :
    ∀ᵐ ω ∂P, ∑' s : Ioi r, ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ :=
  (hM.lintegral_le_and_ae_lt_top 𝕜 isLeast_Ici (fun _ hs ↦ ⟨(mem_Ioi.1 hs).le, hs⟩) hcont hM'
    fun _ hs ↦ le_iSup₂ (f := fun t (_ : t ∈ Ici r) ↦ ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P) _ hs).2 hbdd

omit [SecondCountableTopology ι] [SigmaFiniteFiltration P ℱ] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [CompleteSpace H] in
omit 𝕜 [RCLike 𝕜] in
/-- A process with almost surely càdlàg paths has left values, at which its jumps are at least as
large as the differences with the left limits. -/
private theorem exists_leftValue_process (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    ∃ M' : ι → Ω → H,
      (∀ᵐ ω ∂P, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) ∧
      ∀ᵐ ω ∂P, ∀ s, ‖M s ω - leftLim (M · ω) s‖ₑ ≤ ‖M s ω - M' s ω‖ₑ := by
  classical
  have h (ω : Ω) : ∃ f' : ι → H, IsCadlag (M · ω) →
      (∀ s, ¬ IsMin s → Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (f' s))) ∧
        ∀ s, ‖M s ω - leftLim (M · ω) s‖ₑ ≤ ‖M s ω - f' s‖ₑ := by
    by_cases hω : IsCadlag (M · ω)
    · exact (exists_leftValue hω).imp fun _ hf' _ ↦ hf'
    · exact ⟨0, fun h ↦ (hω h).elim⟩
  choose f' hf' using h
  exact ⟨fun s ω ↦ f' ω s, hcadlag.mono fun ω hω s hs ↦ (hf' ω hω).1 s fun h ↦ h.not_lt hs,
    hcadlag.mono fun ω hω ↦ (hf' ω hω).2⟩

/-- **Bessel's inequality for the jumps of a càdlàg martingale**, with left limits: the expected sum
of the squares `‖M s - M (s-)‖²` over `(r, t]` is at most the second moment of `M t - M r`. The
times isolated on the left do not contribute to the sum; see
`MeasureTheory.Martingale.lintegral_tsum_eNorm_sub_sq_le` for a statement which counts them. -/
theorem lintegral_tsum_eNorm_sub_leftLim_sq_le (hM : Martingale M ℱ P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    ∫⁻ ω, ∑' s : Ioc r t, ‖M s ω - leftLim (M · ω) s‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ‖M t ω - M r ω‖ₑ ^ 2 ∂P := by
  obtain ⟨M', hM', hle⟩ := exists_leftValue_process (r := r) hcadlag
  refine (lintegral_mono_ae ?_).trans (hM.lintegral_tsum_eNorm_sub_sq_le 𝕜
    (hcadlag.mono fun ω h ↦ h.isRightContinuous) (hM'.mono fun ω h s hs ↦ h s hs.1))
  filter_upwards [hle] with ω h
  exact tsum_le_tsum fun s ↦ pow_le_pow_left (h s) 2

/-- For a càdlàg martingale with values in a Hilbert space whose increments from `r` are square
integrable, almost surely the sum of the squares `‖M s - M (s-)‖²` over `(r, t]` is finite for
every `t`. -/
theorem ae_forall_tsum_eNorm_sub_leftLim_sq_lt_top (hM : Martingale M ℱ P)
    (hM₂ : ∀ t, r ≤ t → MemLp (M t - M r) 2 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ∑' s : Ioc r t, ‖M s ω - leftLim (M · ω) s‖ₑ ^ 2 < ∞ := by
  obtain ⟨M', hM', hle⟩ := exists_leftValue_process (r := r) hcadlag
  filter_upwards [hle, hM.ae_forall_tsum_eNorm_sub_sq_lt_top 𝕜 hM₂
    (hcadlag.mono fun ω h ↦ h.isRightContinuous) hM'] with ω h hω t
  exact (tsum_le_tsum fun s : Ioc r t ↦ pow_le_pow_left (h s) 2).trans_lt (hω t)

end MeasureTheory.Martingale
