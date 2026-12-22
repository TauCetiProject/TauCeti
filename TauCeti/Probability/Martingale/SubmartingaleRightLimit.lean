/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq
import TauCeti.Probability.Martingale.Convergence.Submartingale
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Lower
import TauCeti.Probability.Process.Filtration.RightCont

/-!
# Right limits of submartingales

Let `X` be a real submartingale for a filtration `ℱ`, on a finite measure space and with times in a
first countable linear order. No regularity of the paths `s ↦ X s ω`, of the expectations
`s ↦ E[X s]`, or of the filtration is assumed. This file shows that at every time `t` the values
`X s` have a limit `Y t` as `s` decreases to `t`, in `L¹` and almost surely along every countable
set of times, and that these right limits form a submartingale for the right-continuous filtration
`ℱ₊ = ℱ.rightCont`. This is the first step in the construction of a càdlàg version of `X`.

In general `Y t` differs from `X t`, and only `X t ≤ E[Y t | ℱ t]` holds. If `ℱ` is
right-continuous, then `Y t = X t` almost surely exactly when the expectation `s ↦ E[X s]` is
right-continuous at `t`.

The time set may have times `t` which are isolated on the right, that is, with `𝓝[>] t = ⊥`. At
those times `ℱ₊` agrees with `ℱ`, and `Y t` is `X t`.

The limit along a sequence decreasing to `t` comes from the backward convergence theorem for
submartingales. If `Z` is the limit, then `X s - Z`, for `s > t`, is a submartingale with
nonnegative expectations. Its `L¹` norms are then controlled by those at later times, which gives
convergence in `L¹` along all `s`, and Doob's maximal inequalities, for the upper and for the lower
values, give the almost sure convergence.

## Main results

* `MeasureTheory.Submartingale.exists_submartingale_rightCont`: the right limits exist and form a
  submartingale for `ℱ₊`.
* `MeasureTheory.Submartingale.integrable_and_tendsto_nhdsGT_of_ae_tendsto`: an almost sure right
  limit along a countable set of times is integrable and is a limit in `L¹`.
* `MeasureTheory.Submartingale.submartingale_rightCont_of_ae_tendsto`: a process adapted to `ℱ₊`
  and given at each time by such a limit is a submartingale for `ℱ₊`.
* `MeasureTheory.Submartingale.ae_eq_iff_tendsto_integral_nhdsGT`: for a right-continuous
  filtration, the right limit at `t` is `X t` if and only if the expectation is right-continuous
  at `t`.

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

private theorem integral_posPart_le_integral_norm (hX : Submartingale X ℱ μ) (u : ι) :
    ∫ ω, (X⁺) u ω ∂μ ≤ ∫ ω, ‖X u ω‖ ∂μ :=
  integral_mono (hX.pos.integrable u) (hX.integrable u).norm fun ω ↦
    sup_le (le_abs_self (X u ω)) (abs_nonneg _)

variable [IsFiniteMeasure μ]

/-- A submartingale minus a random variable known just after `t`, at the times after `t`. -/
private theorem sub_const_Ioi (hX : Submartingale X ℱ μ)
    (hZ : StronglyMeasurable[ℱ.rightCont t] Z) (hZi : Integrable Z μ) :
    Submartingale (fun s : Ioi t ↦ X s - Z) (ℱ.comp (Subtype.val_monotone (· ∈ Ioi t))) μ := by
  have hZm (s : Ioi t) : StronglyMeasurable[ℱ s] Z := hZ.mono (ℱ.rightCont_le_of_lt s.property)
  refine (hX.comp (Subtype.val_monotone (· ∈ Ioi t))).sub_martingale
    ⟨fun s ↦ ?_, fun {s u} _ ↦ ?_⟩
  · rw [Filtration.comp_apply]
    exact hZm s
  · rw [Filtration.comp_apply, condExp_of_stronglyMeasurable (ℱ.le s) (hZm s) hZi]

/-- The `L¹` norms of a submartingale with nonnegative expectations increase up to a factor `2`. -/
private theorem integral_norm_le_two_mul (hX : Submartingale X ℱ μ) {s u : ι} (hsu : s ≤ u)
    (h0 : 0 ≤ ∫ ω, X s ω ∂μ) : ∫ ω, ‖X s ω‖ ∂μ ≤ 2 * ∫ ω, ‖X u ω‖ ∂μ := by
  have hpos : ∫ ω, (X⁺) s ω ∂μ ≤ ∫ ω, (X⁺) u ω ∂μ := by
    simpa using hX.pos.setIntegral_le hsu MeasurableSet.univ
  have hnorm := hX.integral_posPart_le_integral_norm u
  have hs := integral_abs_eq_two_mul_integral_posPart_sub_integral (hX.integrable s)
  simp only [Pi.posPart_apply, Real.norm_eq_abs] at hpos hnorm ⊢
  linarith

/-- Two-sided maximal inequality for a submartingale with nonnegative expectations. -/
private theorem mul_measure_exists_lt_norm_le (hX : Submartingale X ℱ μ)
    (h0 : ∀ s, 0 ≤ ∫ ω, X s ω ∂μ) (ε : ℝ≥0) {S : Set ι} (hS : S.Countable) {u : ι}
    (hu : ∀ s ∈ S, s ≤ u) :
    ε * μ {ω | ∃ s ∈ S, ε < ‖X s ω‖} ≤ 2 * eLpNorm (X u) 1 μ := by
  have hsub : {ω | ∃ s ∈ S, ε < ‖X s ω‖} ⊆
      {ω | ∃ s ∈ S, (ε : ℝ) < X s ω} ∪ {ω | ∃ s ∈ S, X s ω ≤ -ε} := by
    rintro ω ⟨s, hs, h⟩
    obtain h | h := lt_abs.1 h
    exacts [.inl ⟨s, hs, h⟩, .inr ⟨s, hs, (lt_neg.1 h).le⟩]
  have hnorm := hX.integral_posPart_le_integral_norm u
  rw [two_mul, (hX.integrable u).eLpNorm_one_eq_ofReal_integral_norm]
  grw [measure_mono hsub, measure_union_le, mul_add]
  gcongr
  · refine (hX.mul_measure_exists_mem_lt_le_setIntegral_posPart_of_countable ε hS hu).trans
      (ENNReal.ofReal_le_ofReal (le_trans ?_ hnorm))
    exact setIntegral_le_integral (hX.pos.integrable u) (.of_forall fun ω ↦ posPart_nonneg _)
  · refine (hX.mul_measure_exists_mem_le_neg_le ε hS hu fun s _ ↦ h0 s).trans
      (ENNReal.ofReal_le_ofReal ?_)
    simpa using hnorm

/-- The submartingale inequality passes to a limit in `L¹` of values at earlier times. -/
private theorem setIntegral_le_of_tendsto (hX : Submartingale X ℱ μ) {κ : Type*} {l : Filter κ}
    [l.NeBot] {w : κ → ι} (hZ : Tendsto (fun k ↦ eLpNorm (X (w k) - Z) 1 μ) l (𝓝 0)) {u : ι}
    {A : Set Ω} (h : ∀ᶠ k in l, w k ≤ u ∧ MeasurableSet[ℱ (w k)] A) :
    ∫ ω in A, Z ω ∂μ ≤ ∫ ω in A, X u ω ∂μ := by
  refine le_of_tendsto
    (tendsto_setIntegral_of_L1' Z (.of_forall fun k ↦ hX.integrable (w k)) hZ A) ?_
  filter_upwards [h] with k hk using hX.setIntegral_le hk.1 hk.2

variable [TopologicalSpace ι]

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
  refine hX.setIntegral_le_of_tendsto (w := id) hZ ?_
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
    simpa using hX.setIntegral_le_of_tendsto hZL (A := univ) (u := s)
      ((hwt.eventually_lt_const hs.1).mono fun k hk ↦ ⟨hk.le, .univ⟩)
  have h := (hX.sub_const_Ioi hZ hZi).integral_norm_le_two_mul (s := ⟨s, hs.1⟩)
    (u := ⟨w n, hw n⟩) hs.2.le h0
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
    refine le_trans ?_ ((hX.sub_const_Ioi hZ hZi).mul_measure_exists_lt_norm_le h0 ε
      (S := {s : Ioi t | (s : ι) ∈ T ∧ (s : ι) ≤ u}) ?_ (u := ⟨u, hu⟩) fun s hs ↦ hs.2)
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

variable [FirstCountableTopology ι]

/-- Existence of the right limit at a time which is not isolated on the right. -/
private theorem exists_tendsto_nhdsGT (hX : Submartingale X ℱ μ) (t : ι) [ht : (𝓝[>] t).NeBot] :
    ∃ Z : Ω → ℝ, StronglyMeasurable[ℱ.rightCont t] Z ∧ Integrable Z μ ∧
      Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0) := by
  obtain ⟨w, hw, -, hwt, hwmem⟩ := IsGLB.exists_seq_antitone_tendsto
    (isGLB_of_mem_closure (fun _ h ↦ (mem_Ioi.1 h).le) (mem_closure_iff_nhdsWithin_neBot.2 ht))
    (ht.nonempty_of_mem self_mem_nhdsWithin)
  have hbdd : BddBelow (range fun n ↦ ∫ ω, X (w n) ω ∂μ) := by
    refine ⟨∫ ω, X t ω ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa using hX.setIntegral_le (mem_Ioi.1 (hwmem n)).le MeasurableSet.univ
  obtain ⟨Z, hZm, hZi, -, hZL⟩ := hX.exists_tendsto_of_antitone hw hbdd
  have hZr : StronglyMeasurable[ℱ.rightCont t] Z := by
    refine hZm.mono ?_
    rw [ℱ.rightCont_eq_of_neBot_nhdsGT]
    refine le_iInf₂ fun s hs ↦ ?_
    obtain ⟨n, hn⟩ := (hwt.eventually_lt_const hs).exists
    exact (iInf_le _ n).trans (ℱ.mono hn.le)
  exact ⟨Z, hZr, hZi, hX.tendsto_nhdsGT_of_tendsto_seq hZr hZi hwt hwmem hZL⟩

/-- An almost sure right limit of a submartingale along a countable set of times is integrable, and
is also the right limit in `L¹` along all times. -/
theorem integrable_and_tendsto_nhdsGT_of_ae_tendsto (hX : Submartingale X ℱ μ) {T : Set ι}
    (hT : T.Countable) [hTt : (𝓝[T ∩ Ioi t] t).NeBot]
    (hZ : ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (Z ω))) :
    Integrable Z μ ∧ Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0) := by
  have : (𝓝[>] t).NeBot := hTt.mono (nhdsWithin_mono t inter_subset_right)
  obtain ⟨Z', hZ'm, hZ'i, hZ'L⟩ := hX.exists_tendsto_nhdsGT t
  have hZZ' : Z' =ᵐ[μ] Z := by
    filter_upwards [hZ, hX.ae_tendsto_of_tendsto_nhdsGT hZ'm hZ'i hZ'L hT]
      with ω h₁ h₂ using tendsto_nhds_unique h₂ h₁
  exact ⟨hZ'i.congr hZZ', hZ'L.congr fun s ↦ eLpNorm_congr_ae (.sub .rfl hZZ')⟩

/-- **The submartingale of right limits.** Let `X` be a real submartingale for `ℱ`. There is a
submartingale `Y` for the right-continuous filtration `ℱ₊` such that, at every time `t`, the values
`X s` converge to `Y t` as `s` decreases to `t`: in `L¹`, and almost surely along every countable
set of times. Moreover `X t ≤ E[Y t | ℱ t]`. If `t` is isolated on the right, then the convergence
says nothing, and `Y t = X t`. -/
theorem exists_submartingale_rightCont (hX : Submartingale X ℱ μ) :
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
  · refine ae_le_of_ae_le_trim (hm := ℱ.le t) (ae_le_of_forall_setIntegral_le
      ((hX.integrable t).trim _ (hX.stronglyMeasurable t))
      (integrable_condExp.trim _ stronglyMeasurable_condExp) fun A hA _ ↦ ?_)
    rw [← setIntegral_trim _ (hX.stronglyMeasurable t) hA,
      ← setIntegral_trim _ stronglyMeasurable_condExp hA, setIntegral_condExp (ℱ.le t) (hYi t) hA]
    exact hXY t A hA

/-- **A process of right limits of a submartingale is a submartingale.** Let `X` be a real
submartingale for `ℱ`, and `Y` a process adapted to the right-continuous filtration `ℱ₊`. Suppose
that, for each time `t`, almost surely `Y t` is the limit of `X s` as `s` decreases to `t` in a
countable set `T` of times which accumulates at `t` from the right, or `Y t = X t` if `t` is
isolated on the right. Then `Y` is a submartingale for `ℱ₊`. The exceptional event may depend on
`t`, and the expectations of `X` need not be right-continuous. -/
theorem submartingale_rightCont_of_ae_tendsto (hX : Submartingale X ℱ μ)
    (hY : StronglyAdapted ℱ.rightCont Y) {T : Set ι} (hT : T.Countable)
    (hTt : ∀ t, 𝓝[>] t ≠ ⊥ → 𝓝[T ∩ Ioi t] t ≠ ⊥)
    (hlim : ∀ t, 𝓝[>] t ≠ ⊥ → ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (Y t ω)))
    (hbot : ∀ t, 𝓝[>] t = ⊥ → Y t =ᵐ[μ] X t) : Submartingale Y ℱ.rightCont μ := by
  obtain ⟨Y', hY', -, hY'bot, -, hY'T⟩ := hX.exists_submartingale_rightCont
  refine hY'.congr hY fun t ↦ ?_
  by_cases ht : 𝓝[>] t = ⊥
  · rw [hY'bot t ht]
    exact (hbot t ht).symm
  · have : (𝓝[T ∩ Ioi t] t).NeBot := ⟨hTt t ht⟩
    filter_upwards [hlim t ht, hY'T T hT t] with ω h₁ h₂ using tendsto_nhds_unique h₂ h₁

/-- **Right limits and mean right-continuity.** Let `X` be a real submartingale for a
right-continuous filtration `ℱ`. The right limit `Z` of `X` at `t` in `L¹` is almost surely `X t` if
and only if `s ↦ E[X s]` is right-continuous at `t`. -/
theorem ae_eq_iff_tendsto_integral_nhdsGT [ℱ.IsRightContinuous] (hX : Submartingale X ℱ μ)
    [(𝓝[>] t).NeBot] (hZi : Integrable Z μ)
    (hZ : Tendsto (fun s ↦ eLpNorm (X s - Z) 1 μ) (𝓝[>] t) (𝓝 0)) :
    Z =ᵐ[μ] X t ↔
      Tendsto (fun s ↦ ∫ ω, X s ω ∂μ) (𝓝[>] t) (𝓝 (∫ ω, X t ω ∂μ)) := by
  obtain ⟨Y, hY, hXY, -, hYL, -⟩ := hX.exists_submartingale_rightCont
  have hYZ : Y t =ᵐ[μ] Z := ae_eq_of_tendsto_eLpNorm_sub one_ne_zero le_rfl (hYL t) hZ
  -- Since `ℱ` is right-continuous, the right limit is known at time `t`, so it is at least `X t`.
  have hYm : StronglyMeasurable[ℱ t] (Y t) :=
    (hY.stronglyMeasurable t).mono (Filtration.IsRightContinuous.RC t)
  have hle : X t ≤ᵐ[μ] Z := by
    have h := hXY t
    rw [condExp_of_stronglyMeasurable (ℱ.le t) hYm (hY.integrable t)] at h
    exact h.trans hYZ.le
  have hint := tendsto_integral_of_L1' Z (.of_forall hX.integrable) hZ
  rw [Filter.eventuallyEq_comm, ← integral_eq_iff_of_ae_le (hX.integrable t) hZi hle]
  exact ⟨fun h ↦ h ▸ hint, fun h ↦ tendsto_nhds_unique h hint⟩

end MeasureTheory.Submartingale
