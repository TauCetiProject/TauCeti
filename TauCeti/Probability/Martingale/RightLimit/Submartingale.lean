/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Convergence.Submartingale
import TauCeti.Probability.Martingale.MaximalInequality.Lower
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Process.Filtration.RightCont
import TauCeti.Probability.Process.RightLimit
import TauCeti.Topology.Order.LeftRight

/-!
# Right limits of submartingales

Let `X` be a real submartingale for a filtration `ℱ`, with times in a linear order. The right
neighbourhoods `𝓝[>] t` have to be countably generated, which holds in every first countable order.
The measure need not be finite, only σ-finite on every σ-algebra of `ℱ`. No regularity of the paths
`s ↦ X s ω`, of the expectations `s ↦ E[X s]`, or of the filtration is assumed. This file shows that
at every time `t` the values `X s` have a limit `Y t` as `s` decreases to `t`, in `L¹` and almost
surely along every countable set of times, and that these right limits form a submartingale for the
right-continuous filtration `ℱ₊ = ℱ.rightCont`.

In general `Y t` differs from `X t`, and only `X t ≤ E[Y t | ℱ t]` holds. If `ℱ` is
right-continuous, then `Y t = X t` almost surely exactly when the expectation `s ↦ E[X s]` is
right-continuous at `t`.

The time set may have times `t` which are isolated on the right, that is, with `𝓝[>] t = ⊥`. At
those times `ℱ₊` agrees with `ℱ`, and `Y t` is `X t`.

Under the usual conditions, and for a second countable time set, the process `Y` can moreover be
taken with càdlàg paths. It is a submartingale for `ℱ`, and it is a modification of `X` if and only
if `s ↦ E[X s]` is right-continuous at every time.

The limit along a sequence decreasing to `t` comes from the backward convergence theorem for
submartingales. If `Z` is the limit, then `X s - Z`, for `s > t`, is a submartingale with
nonnegative expectations. Its `L¹` norms are then controlled by those at later times, which gives
convergence in `L¹` along all `s`, and Doob's maximal inequalities, for the upper and for the lower
values, give the almost sure convergence.

## Main results

* `MeasureTheory.Submartingale.exists_submartingale_rightCont`: the right limits exist and form a
  submartingale for `ℱ₊`.
* `MeasureTheory.Submartingale.integrable_and_tendsto_nhdsGT_of_ae_tendsto`: an almost sure right
  limit along any set of times accumulating at `t` from the right is integrable and is a limit in
  `L¹`.
* `MeasureTheory.Submartingale.submartingale_rightCont_of_ae_tendsto`: a process adapted to `ℱ₊`
  and given at each time by such a limit is a submartingale for `ℱ₊`.
* `MeasureTheory.Submartingale.ae_eq_iff_tendsto_integral_nhdsGT`: for a right-continuous
  filtration, the right limit at `t` is `X t` if and only if the expectation is right-continuous
  at `t`.
* `MeasureTheory.Submartingale.tendsto_integral_nhdsGT_of_ae_tendsto`: the expectation is
  right-continuous at a time at which the paths are.
* `MeasureTheory.Submartingale.exists_isCadlag_submartingale`: under the usual conditions, the
  submartingale of right limits with càdlàg paths.
* `MeasureTheory.Submartingale.exists_isCadlag_submartingale_ae_eq_iff`: under the usual
  conditions, there is a modification which is a submartingale with càdlàg paths if and only if the
  expectation is right-continuous at every time.

## References

* C. Dellacherie, P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982, VI.2–VI.4.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Proposition 1.3.14 and Theorem 1.3.13.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Submartingale

variable {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ι mΩ} {X Y : ι → Ω → ℝ} {Z : Ω → ℝ} {t : ι}

variable [SigmaFiniteFiltration μ ℱ] [TopologicalSpace ι]

/-- The submartingale inequality between `X t` and a right limit of `X` at `t` in `L¹`. -/
private theorem setIntegral_le_of_tendsto_nhdsGT (hX : Submartingale X ℱ μ) [(𝓝[>] t).NeBot]
    (hZ : Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0)) {A : Set Ω}
    (hA : MeasurableSet[ℱ t] A) : ∫ ω in A, X t ω ∂μ ≤ ∫ ω in A, Z ω ∂μ := by
  refine ge_of_tendsto (tendsto_setIntegral_of_L1' Z (.of_forall hX.integrable) hZ A) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using hX.setIntegral_le (mem_Ioi.1 hs).le hA

variable [OrderTopology ι]

/-- The submartingale inequality between a right limit of `X` at `t` in `L¹` and a later value. -/
private theorem setIntegral_le_of_tendsto_nhdsGT_of_lt (hX : Submartingale X ℱ μ)
    [(𝓝[>] t).NeBot] (hZ : Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0)) {u : ι}
    (htu : t < u) {A : Set Ω} (hA : MeasurableSet[ℱ.rightCont t] A) :
    ∫ ω in A, Z ω ∂μ ≤ ∫ ω in A, X u ω ∂μ := by
  refine hX.setIntegral_le_of_tendsto_eLpNorm (v := id) hZ ?_
  filter_upwards [Ioo_mem_nhdsGT htu] with s hs
  exact ⟨hs.2.le, ℱ.rightCont_le_of_lt hs.1 _ hA⟩

/-- Convergence in `L¹` along one sequence decreasing to `t` gives convergence along all times. -/
private theorem tendsto_nhdsGT_of_tendsto_seq (hX : Submartingale X ℱ μ)
    (hZ : StronglyMeasurable[ℱ.rightCont t] Z) (hZi : Integrable Z μ) {w : ℕ → ι}
    (hwt : Tendsto w atTop (𝓝 t)) (hw : ∀ n, t < w n)
    (hZL : Tendsto (fun n ↦ eLpNorm (X (w n) - Z) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0) := by
  have h2 := ENNReal.Tendsto.const_mul (a := 2) hZL (.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at h2
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h2 ε hε).exists
  filter_upwards [Ioo_mem_nhdsGT (hw n)] with s hs
  refine le_trans ?_ hn
  have h0 : 0 ≤ ∫ ω, (X s - Z) ω ∂μ := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hX.integrable s) hZi, sub_nonneg]
    simpa using hX.setIntegral_le_of_tendsto_eLpNorm hZL (A := univ) (u := s)
      ((hwt.eventually_lt_const hs.1).mono fun k hk ↦ ⟨hk.le, .univ⟩)
  have h := (hX.sub_const_Ioi hZ hZi).integral_norm_le_two_mul (i := ⟨s, hs.1⟩)
    (j := ⟨w n, hw n⟩) hs.2.le h0
  rw [((hX.integrable _).sub hZi).eLpNorm_one_eq_ofReal_integral_norm,
    ((hX.integrable _).sub hZi).eLpNorm_one_eq_ofReal_integral_norm,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal h

/-- A right limit in `L¹` is an almost sure limit along every countable set of times. -/
private theorem ae_tendsto_of_tendsto_nhdsGT (hX : Submartingale X ℱ μ) [(𝓝[>] t).NeBot]
    (hZ : StronglyMeasurable[ℱ.rightCont t] Z) (hZi : Integrable Z μ)
    (hZL : Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0)) {T : Set ι}
    (hT : T.Countable) : ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (Z ω)) := by
  -- It is enough that, for each `ε > 0`, almost surely `X s` is eventually `ε`-close to `Z`.
  suffices h : ∀ ε : ℝ≥0, 0 < ε → ∀ᵐ ω ∂μ, ∀ᶠ s in 𝓝[T ∩ Ioi t] t, ‖X s ω - Z ω‖ ≤ ε by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ h (1 / (n + 1)) (by positivity)] with ω hω
    refine Metric.nhds_basis_closedBall_inv_nat_succ.tendsto_right_iff.2 fun n _ ↦ ?_
    simpa [dist_eq_norm] using hω n
  intro ε hε
  have h0 (s : Ioi t) : 0 ≤ ∫ ω, (X s - Z) ω ∂μ := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hX.integrable _) hZi, sub_nonneg]
    simpa using hX.setIntegral_le_of_tendsto_nhdsGT_of_lt hZL s.property .univ
  -- The maximal inequality on the times of `T` between `t` and `u`.
  have hle (u : ι) (hu : t < u) : ε * μ {ω | ¬∀ᶠ s in 𝓝[T ∩ Ioi t] t, ‖X s ω - Z ω‖ ≤ ε} ≤
      2 * eLpNorm (X u - Z) 1 μ := by
    refine le_trans ?_ ((hX.sub_const_Ioi hZ hZi).mul_measure_exists_mem_lt_norm_le ε
      (S := {s : Ioi t | (s : ι) ∈ T ∧ (s : ι) ≤ u}) ?_ (T := ⟨u, hu⟩) (fun s hs ↦ hs.2)
      fun s _ ↦ h0 s)
    · refine mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _
      by_contra hcon
      refine hω ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)]
        with s hs hsu
      exact not_lt.1 fun hlt ↦ hcon ⟨⟨s, hs.2⟩, ⟨hs.1, (mem_Iio.1 hsu).le⟩, hlt⟩
    · exact (hT.preimage Subtype.val_injective).mono fun s hs ↦ hs.1
  have h2 := ENNReal.Tendsto.const_mul (a := 2) hZL (.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at h2
  have hzero := ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono hle)
  exact (mul_eq_zero.1 (le_antisymm hzero zero_le)).resolve_left (by simpa using hε.ne')

/-- Existence of the right limit at a time which is not isolated on the right. -/
private theorem exists_tendsto_nhdsGT (hX : Submartingale X ℱ μ) (t : ι) [ht : (𝓝[>] t).NeBot]
    [(𝓝[>] t).IsCountablyGenerated] :
    ∃ Z : Ω → ℝ, StronglyMeasurable[ℱ.rightCont t] Z ∧ Integrable Z μ ∧
      Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0) := by
  obtain ⟨w, hw, hwt, hwmem⟩ :=
    TauCeti.exists_seq_strictAnti_tendsto_of_le_nhdsGT le_rfl (self_mem_nhdsWithin (s := Ioi t))
  replace hwt : Tendsto w atTop (𝓝 t) := hwt.mono_right nhdsWithin_le_nhds
  have hbdd : BddBelow (range fun n ↦ ∫ ω, X (w n) ω ∂μ) := by
    refine ⟨∫ ω, X t ω ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa using hX.setIntegral_le (mem_Ioi.1 (hwmem n)).le MeasurableSet.univ
  have : SigmaFinite (μ.trim ((iInf_le (fun n ↦ ℱ (w n)) 0).trans (ℱ.le (w 0)))) :=
    sigmaFiniteTrim_mono _ (le_iInf fun n ↦ ℱ.mono (mem_Ioi.1 (hwmem n)).le)
  obtain ⟨Z, hZm, hZi, -, hZL⟩ := hX.exists_tendsto_of_antitone hw.antitone hbdd
  have hZr : StronglyMeasurable[ℱ.rightCont t] Z := by
    refine hZm.mono ?_
    rw [ℱ.rightCont_eq_of_neBot_nhdsGT]
    refine le_iInf₂ fun s hs ↦ ?_
    obtain ⟨n, hn⟩ := (hwt.eventually_lt_const hs).exists
    exact (iInf_le _ n).trans (ℱ.mono hn.le)
  exact ⟨Z, hZr, hZi, hX.tendsto_nhdsGT_of_tendsto_seq hZr hZi hwt hwmem hZL⟩

/-- An almost sure right limit of a submartingale at `t`, along any set of times which accumulates
at `t` from the right, is integrable, and is also the right limit in `L¹` along all times. -/
theorem integrable_and_tendsto_nhdsGT_of_ae_tendsto (hX : Submartingale X ℱ μ)
    [(𝓝[>] t).IsCountablyGenerated] {T : Set ι} [hTt : (𝓝[T ∩ Ioi t] t).NeBot]
    (hZ : ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (Z ω))) :
    Integrable Z μ ∧ Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0) := by
  have : (𝓝[>] t).NeBot := hTt.mono (nhdsWithin_mono t inter_subset_right)
  obtain ⟨Z', -, hZ'i, hZ'L⟩ := hX.exists_tendsto_nhdsGT t
  -- Compare the two limits along a sequence of times of `T` with almost sure convergence to `Z'`.
  have hZ'T : Tendsto (fun s ↦ eLpNorm (X s - Z') 1 μ) (𝓝[T ∩ Ioi t] t) (𝓝 0) :=
    hZ'L.mono_left (nhdsWithin_mono t inter_subset_right)
  have : (𝓝[T ∩ Ioi t] t).IsCountablyGenerated := by
    rw [inter_comm, nhdsWithin_inter']
    infer_instance
  obtain ⟨u, hu, huZ'⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hZ'T).exists_seq_tendsto_ae'
  have hZZ' : Z' =ᵐ[μ] Z := by
    filter_upwards [hZ, huZ'] with ω h₁ h₂ using tendsto_nhds_unique h₂ (h₁.comp hu)
  exact ⟨hZ'i.congr hZZ', hZ'L.congr fun s ↦ eLpNorm_congr_ae (.sub .rfl hZZ')⟩

/-- **The submartingale of right limits.** Let `X` be a real submartingale for `ℱ`. There is a
submartingale `Y` for the right-continuous filtration `ℱ₊` such that, at every time `t`, the values
`X s` converge to `Y t` as `s` decreases to `t`: in `L¹`, and almost surely along every countable
set of times. Moreover `X t ≤ E[Y t | ℱ t]`. If `t` is isolated on the right, then the convergence
says nothing, and `Y t = X t`. -/
theorem exists_submartingale_rightCont [∀ t : ι, (𝓝[>] t).IsCountablyGenerated]
    (hX : Submartingale X ℱ μ) :
    ∃ Y : ι → Ω → ℝ, Submartingale Y ℱ.rightCont μ ∧
      (∀ t, X t ≤ᵐ[μ] μ[Y t | ℱ t]) ∧
      (∀ t, 𝓝[>] t = ⊥ → Y t = X t) ∧
      (∀ t, Tendsto (fun s ↦ eLpNorm (X s - Y t) 1 μ) (𝓝[>] t) (𝓝 0)) ∧
      ∀ T : Set ι, T.Countable →
        ∀ t, ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (Y t ω)) := by
  have hex (t : ι) : ∃ Z : Ω → ℝ, StronglyMeasurable[ℱ.rightCont t] Z ∧ Integrable Z μ ∧
      (𝓝[>] t = ⊥ → Z = X t) ∧
      Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0) ∧
      ∀ T : Set ι, T.Countable →
        ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (Z ω)) := by
    obtain ht | ht := (𝓝[>] t).eq_or_neBot
    · have hbot (T : Set ι) : 𝓝[T ∩ Ioi t] t = ⊥ :=
        le_bot_iff.1 ((nhdsWithin_mono t inter_subset_right).trans_eq ht)
      exact ⟨X t, (hX.stronglyMeasurable t).mono (ℱ.le_rightCont t), hX.integrable t,
        fun _ ↦ rfl, by simp [ht], fun T _ ↦ by simp [hbot]⟩
    · obtain ⟨Z, hZm, hZi, hZ⟩ := hX.exists_tendsto_nhdsGT t
      exact ⟨Z, hZm, hZi, fun h ↦ absurd h ht.ne, hZ,
        fun T hT ↦ hX.ae_tendsto_of_tendsto_nhdsGT hZm hZi hZ hT⟩
  choose Y hYm hYi hYbot hYL hYT using hex
  have hXY (t : ι) (A : Set Ω) (hA : MeasurableSet[ℱ t] A) :
      ∫ ω in A, X t ω ∂μ ≤ ∫ ω in A, Y t ω ∂μ := by
    obtain ht | ht := (𝓝[>] t).eq_or_neBot
    · rw [hYbot t ht]
    · exact hX.setIntegral_le_of_tendsto_nhdsGT (hYL t) hA
  refine ⟨Y, submartingale_of_setIntegral_le hYm hYi fun t u htu A hA ↦ ?_, fun t ↦ ?_, hYbot,
    hYL, fun T hT t ↦ hYT t T hT⟩
  · obtain rfl | htu := htu.eq_or_lt
    · rfl
    refine le_trans ?_ (hXY u A (ℱ.rightCont_le_of_lt htu _ hA))
    obtain ht | ht := (𝓝[>] t).eq_or_neBot
    · rw [hYbot t ht]
      rw [ℱ.rightCont_eq_of_nhdsGT_eq_bot ht] at hA
      exact hX.setIntegral_le htu.le hA
    · exact hX.setIntegral_le_of_tendsto_nhdsGT_of_lt (hYL t) htu hA
  · exact ae_le_condExp_of_forall_setIntegral_le (ℱ.le t) (hYi t)
      (fun _ _ _ ↦ (hX.integrable t).integrableOn) (fun A hA _ ↦ hXY t A hA)
      (hX.stronglyMeasurable t).aestronglyMeasurable

/-- **A process of right limits of a submartingale is a submartingale.** Let `X` be a real
submartingale for `ℱ`, and `Y` a process adapted to the right-continuous filtration `ℱ₊`. Suppose
that, for each time `t`, almost surely `Y t` is the limit of `X s` as `s` decreases to `t` in a
set `T t` of times which accumulates at `t` from the right, or `Y t = X t` if `t` is isolated on the
right. Then `Y` is a submartingale for `ℱ₊`. The set `T t` and the exceptional event may depend on
`t`, and the expectations of `X` need not be right-continuous. -/
theorem submartingale_rightCont_of_ae_tendsto [∀ t : ι, (𝓝[>] t).IsCountablyGenerated]
    (hX : Submartingale X ℱ μ) (hY : StronglyAdapted ℱ.rightCont Y) {T : ι → Set ι}
    (hTt : ∀ t, 𝓝[>] t ≠ ⊥ → 𝓝[T t ∩ Ioi t] t ≠ ⊥)
    (hlim : ∀ t, 𝓝[>] t ≠ ⊥ → ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T t ∩ Ioi t] t) (𝓝 (Y t ω)))
    (hbot : ∀ t, 𝓝[>] t = ⊥ → Y t =ᵐ[μ] X t) : Submartingale Y ℱ.rightCont μ := by
  obtain ⟨Y', hY', -, hY'bot, hY'L, -⟩ := hX.exists_submartingale_rightCont
  refine hY'.congr hY fun t ↦ ?_
  by_cases ht : 𝓝[>] t = ⊥
  · rw [hY'bot t ht]
    exact (hbot t ht).symm
  · have : (𝓝[>] t).NeBot := ⟨ht⟩
    have : (𝓝[T t ∩ Ioi t] t).NeBot := ⟨hTt t ht⟩
    exact ae_eq_of_tendsto_eLpNorm_sub one_ne_zero le_rfl (hY'L t)
      (hX.integrable_and_tendsto_nhdsGT_of_ae_tendsto (hlim t ht)).2

/-- **Right limits and mean right-continuity.** Let `X` be a real submartingale for a
right-continuous filtration `ℱ`. The right limit `Z` of `X` at `t` in `L¹` is almost surely `X t` if
and only if `s ↦ E[X s]` is right-continuous at `t`. -/
theorem ae_eq_iff_tendsto_integral_nhdsGT [ℱ.IsRightContinuous] (hX : Submartingale X ℱ μ)
    [(𝓝[>] t).NeBot] [(𝓝[>] t).IsCountablyGenerated]
    (hZ : Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0)) :
    Z =ᵐ[μ] X t ↔
      Tendsto (fun s ↦ ∫ ω, X s ω ∂μ) (𝓝[>] t) (𝓝 (∫ ω, X t ω ∂μ)) := by
  obtain ⟨Z', hZ'm, hZ'i, hZ'L⟩ := hX.exists_tendsto_nhdsGT t
  have hZ'Z : Z' =ᵐ[μ] Z := ae_eq_of_tendsto_eLpNorm_sub one_ne_zero le_rfl hZ'L hZ
  -- Since `ℱ` is right-continuous, the right limit is known at time `t`, so it is at least `X t`.
  have hle : X t ≤ᵐ[μ] Z := by
    have h := ae_le_condExp_of_forall_setIntegral_le (ℱ.le t) hZ'i
      (fun _ _ _ ↦ (hX.integrable t).integrableOn)
      (fun A hA _ ↦ hX.setIntegral_le_of_tendsto_nhdsGT hZ'L hA)
      (hX.stronglyMeasurable t).aestronglyMeasurable
    rw [condExp_of_stronglyMeasurable (ℱ.le t) (hZ'm.mono (Filtration.IsRightContinuous.RC t))
      hZ'i] at h
    exact h.trans hZ'Z.le
  have hint := tendsto_integral_of_L1' Z (.of_forall hX.integrable) hZ
  rw [Filter.eventuallyEq_comm, ← integral_eq_iff_of_ae_le (hX.integrable t) (hZ'i.congr hZ'Z) hle]
  exact ⟨fun h ↦ h ▸ hint, fun h ↦ tendsto_nhds_unique h hint⟩

/-- The expectation of a submartingale `X` is right-continuous at `t` if almost every path is. -/
theorem tendsto_integral_nhdsGT_of_ae_tendsto (hX : Submartingale X ℱ μ)
    [(𝓝[>] t).IsCountablyGenerated] (h : ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[>] t) (𝓝 (X t ω))) :
    Tendsto (fun s ↦ ∫ ω, X s ω ∂μ) (𝓝[>] t) (𝓝 (∫ ω, X t ω ∂μ)) := by
  rcases eq_or_neBot (𝓝[>] t) with ht | ht
  · simp [ht]
  have : (𝓝[univ ∩ Ioi t] t).NeBot := by rwa [univ_inter]
  exact tendsto_integral_of_L1' _ (.of_forall hX.integrable)
    (hX.integrable_and_tendsto_nhdsGT_of_ae_tendsto (T := univ) (by rwa [univ_inter])).2

section Cadlag

variable [SecondCountableTopology ι] [ℱ.IsRightContinuous] [ℱ.IsComplete μ]

/-- **The càdlàg submartingale of right limits.** Assume the usual conditions, and let `X` be a real
submartingale. No regularity of its paths or of its expectation is assumed. There is a submartingale
`Y` all of whose paths are càdlàg such that, at every time `t`, the values `X s` converge to `Y t`
in `L¹` as `s` decreases to `t`. Moreover `X t ≤ Y t` almost surely, with equality if and only if
`s ↦ E[X s]` is right-continuous at `t`, which holds for all `t` outside a countable set and for all
`t` isolated on the right. -/
theorem exists_isCadlag_submartingale (hX : Submartingale X ℱ μ) :
    ∃ Y : ι → Ω → ℝ, Submartingale Y ℱ μ ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ t, X t ≤ᵐ[μ] Y t) ∧
      (∀ t, Tendsto (fun s ↦ eLpNorm (X s - Y t) 1 μ) (𝓝[>] t) (𝓝 0)) ∧
      (∀ t, Y t =ᵐ[μ] X t ↔
        Tendsto (fun s ↦ ∫ ω, X s ω ∂μ) (𝓝[>] t) (𝓝 (∫ ω, X t ω ∂μ))) ∧
      {t | ¬Y t =ᵐ[μ] X t}.Countable := by
  -- take the right limits along a countable dense set containing the times isolated on the right
  obtain ⟨T, hT, hTd, hiso⟩ :=
    TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  obtain ⟨Y, hY, hcad, hYT⟩ := hX.stronglyAdapted.exists_isCadlag_ae_eq_rightLimWithin hT hTd hiso
    (hX.ae_forall_exists_tendsto_nhdsGT hT) (hX.ae_forall_exists_tendsto_nhdsLT hT)
  -- at each time, these are the right limits among all times
  obtain ⟨Z, hZ, hXZ, hZbot, hZL, hZT⟩ := hX.exists_submartingale_rightCont
  rw [Filtration.IsRightContinuous.eq] at hZ
  have hYZ (t : ι) : Y t =ᵐ[μ] Z t := by
    filter_upwards [hYT, hZT T hT t] with ω h h'
    rw [h t]
    rcases eq_or_neBot (𝓝[>] t) with ht | ht
    · rw [TauCeti.rightLimWithin_eq_of_nhdsGT_eq_bot _ T ht, hZbot t ht]
    · have : (𝓝[T ∩ Ioi t] t).NeBot := hTd.nhdsWithin_inter_Ioi_neBot
      exact h'.rightLimWithin_eq
  have hXY (t : ι) : X t ≤ᵐ[μ] Y t := by
    have h := hXZ t
    rw [condExp_of_stronglyMeasurable (ℱ.le t) (hZ.stronglyMeasurable t) (hZ.integrable t)] at h
    exact h.trans (hYZ t).symm.le
  have hL (t : ι) : Tendsto (fun s ↦ eLpNorm (X s - Y t) 1 μ) (𝓝[>] t) (𝓝 0) :=
    (hZL t).congr fun s ↦ eLpNorm_congr_ae (.sub .rfl (hYZ t).symm)
  have hiff (t : ι) : Y t =ᵐ[μ] X t ↔
      Tendsto (fun s ↦ ∫ ω, X s ω ∂μ) (𝓝[>] t) (𝓝 (∫ ω, X t ω ∂μ)) := by
    rcases eq_or_neBot (𝓝[>] t) with ht | ht
    · exact iff_of_true ((hYZ t).trans (.of_eq (hZbot t ht))) (by simp [ht])
    · exact hX.ae_eq_iff_tendsto_integral_nhdsGT (hL t)
  have hmono : Monotone fun t ↦ ∫ ω, X t ω ∂μ := fun s t hst ↦ by
    simpa using hX.setIntegral_le hst MeasurableSet.univ
  exact ⟨Y, hZ.congr hY fun t ↦ (hYZ t).symm, hcad, hXY, hL, hiff,
    hmono.countable_not_continuousAt.mono fun t ↦ mt fun hc : ContinuousAt _ t ↦
      (hiff t).2 (hc.mono_left nhdsWithin_le_nhds)⟩

/-- **Existence of a càdlàg modification of a submartingale.** Assume the usual conditions. A real
submartingale `X` has a modification which is a submartingale and all of whose paths are càdlàg if
and only if the expectation `s ↦ E[X s]` is right-continuous at every time. -/
theorem exists_isCadlag_submartingale_ae_eq_iff (hX : Submartingale X ℱ μ) :
    (∃ Y : ι → Ω → ℝ, Submartingale Y ℱ μ ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[μ] X t) ↔
      ∀ t, Tendsto (fun s ↦ ∫ ω, X s ω ∂μ) (𝓝[>] t) (𝓝 (∫ ω, X t ω ∂μ)) := by
  constructor
  · rintro ⟨Y, hY, hcad, hYX⟩ t
    simp_rw [← fun s ↦ integral_congr_ae (hYX s)]
    exact hY.tendsto_integral_nhdsGT_of_ae_tendsto
      (.of_forall fun ω ↦ (hcad ω).isRightContinuous t)
  · intro h
    obtain ⟨Y, hY, hcad, -, -, hiff, -⟩ := hX.exists_isCadlag_submartingale
    exact ⟨Y, hY, hcad, fun t ↦ (hiff t).2 (h t)⟩

end Cadlag

end MeasureTheory.Submartingale
