/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Foretellable.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.LeftRight

/-!
# Attained infima and restrictions of foretellable times

An infimum of countably many foretellable times need not be foretellable: on `ℝ≥0` every stopping
time `τ` is the decreasing limit of the foretellable times `τ + 1 / n`. For a right-continuous
filtration it is foretellable if the infimum is almost surely attained
(`TauCeti.isForetellable_of_forall_le_of_exists_eq`).

This gives the stability property of foretellable times on which section theorems rest: for
foretellable `σ` and `τ`, the restriction of `σ` to the event `{σ < τ}`, equal to `⊤` elsewhere, is
foretellable (`TauCeti.IsForetellable.piecewise_lt_top`). It is the attained infimum of the
restrictions of `σ` to `{σ ≤ ρ m}`, where the stopping times `ρ m` announce `τ`. The restriction of
a foretellable `σ` to `{σ ≤ ρ}` is foretellable for every stopping time `ρ`, and every filtration
(`TauCeti.IsForetellable.piecewise_le_top`).

The measure only enters through its null sets, so it is only assumed to be s-finite.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Lemma 4.15.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Restriction

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {σ ρ : Ω → WithTop ι}

/-- The restriction of a foretellable time `σ` to the event `{σ ≤ ρ}`, equal to `⊤` elsewhere, is
foretellable for every stopping time `ρ`. -/
theorem IsForetellable.piecewise_le_top [DecidablePred (· ∈ {ω | σ ω ≤ ρ ω})]
    (hσ : IsForetellable 𝓕 σ P) (hρ : IsStoppingTime 𝓕 ρ) :
    IsForetellable 𝓕 ({ω | σ ω ≤ ρ ω}.piecewise σ fun _ ↦ ⊤) P := by
  classical
  refine ⟨hσ.isStoppingTime.piecewise_top (hσ.isStoppingTime.measurableSet_le_stopping_time hρ), ?_⟩
  obtain ⟨α, hα, hασ⟩ := hσ.exists_announces
  obtain ⟨c, hc⟩ := TauCeti.exists_announces (⊤ : WithTop ι)
  -- Follow `α n` as long as it is strictly below `ρ`, then move on to a sequence announcing `⊤`.
  let G (n : ℕ) : Set Ω := {ω | σ ω ≤ (⊥ : ι)} ∪ {ω | ρ ω ≤ α n ω}ᶜ
  have hG (n : ℕ) : MeasurableSet[(hα n).measurableSpace] (G n) :=
    ((hα n).le_measurableSpace_of_const_le (fun _ ↦ bot_le) _ (hσ.isStoppingTime ⊥)).union
      (hρ.measurableSet_stopping_time_le (hα n)).compl
  have hcn (n : ℕ) : IsStoppingTime 𝓕 fun _ ↦ c n := by
    simpa using (isForetellable_const (P := P) (𝓕 := 𝓕) (c n)).isStoppingTime
  refine ⟨fun n ↦ (G n).piecewise (α n) fun ω ↦ max (α n ω) (c n), fun n ↦
    (hα n).piecewise ((hα n).max (hcn n)) (hG n)
      ((hα n).measurableSpace_mono ((hα n).max (hcn n)) (fun _ ↦ le_max_left _ _) _ (hG n)), ?_⟩
  filter_upwards [hασ] with ω hω
  by_cases hle : σ ω ≤ ρ ω
  · have hmem (n : ℕ) : ω ∈ G n := by
      rcases eq_bot_or_bot_lt (σ ω) with h0 | h0
      · exact Or.inl h0.le
      · exact Or.inr (not_le.2 ((hω.lt h0 n).trans_le hle))
    simpa [hmem, hle] using hω
  · have hlt : ρ ω < σ ω := not_le.1 hle
    simpa [Set.piecewise, G, hle, (bot_le.trans_lt hlt).ne'] using hω.ite_lt_sup hc le_top hlt

end Restriction

section Infimum

/-- Let `u · ω` announce `T ω` almost surely, for a finite measure `P`, and let `e` be a sequence of
levels. Along a subsequence `m`, the event that `u (m k)` has not yet reached one of the levels
`e 0, …, e k` which are strictly below `T` has measure at most `ε k`. -/
private theorem exists_strictMono_measure_le [IsFiniteMeasure P] [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}
    {T : Ω → WithTop ι} (hT : IsStoppingTime 𝓕 T) {u : ℕ → Ω → WithTop ι}
    (hu : ∀ n, IsStoppingTime 𝓕 (u n)) (hann : ∀ᵐ ω ∂P, Announces (u · ω) (T ω))
    (e : ℕ → WithTop ι) {ε : ℕ → ℝ≥0∞} (hε : ∀ k, 0 < ε k) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ k, P {ω | ∃ j ≤ k, e j < T ω ∧ u (m k) ω < e j} ≤ ε k := by
  have hmeas {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) : Measurable ρ :=
    hρ.measurable_iSup.mono (iSup_le 𝓕.le) le_rfl
  refine extraction_forall_of_eventually
    (P := fun k n ↦ P {ω | ∃ j ≤ k, e j < T ω ∧ u n ω < e j} ≤ ε k) fun k ↦ ?_
  have hlim : Tendsto (fun n ↦ P {ω | ∃ j ≤ k, e j < T ω ∧ u n ω < e j}) atTop (𝓝 (P ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty (fun n ↦ ?_) ?_
    · simp only [ofPred_exists]
      exact .iUnion fun j ↦ (MeasurableSet.const _).inter <|
        (measurableSet_lt measurable_const (hmeas hT)).inter
          (measurableSet_lt (hmeas (hu n)) measurable_const)
    · filter_upwards [hann] with ω hω
      have hev : ∀ᶠ n in atTop, ∀ j ≤ k, e j < T ω → e j ≤ u n ω :=
        (finite_Iic k).eventually_all.2 fun j _ ↦ eventually_imp_distrib_left.2 hω.eventually_le
      filter_upwards [hev] with n hn
      simpa using hn
  rw [measure_empty] at hlim
  exact (hlim.eventually_lt_const (hε k)).mono fun _ h ↦ h.le

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]

/-- The case of `TauCeti.isForetellable_of_forall_le_of_exists_eq` of a finite measure and a
sequence of foretellable times. -/
private theorem isForetellable_of_forall_le_of_exists_eq_nat [IsFiniteMeasure P]
    {T : ℕ → Ω → WithTop ι} (hT : ∀ i, IsForetellable 𝓕 (T i) P) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) (hle : ∀ᵐ ω ∂P, ∀ i, τ ω ≤ T i ω)
    (heq : ∀ᵐ ω ∂P, ∃ i, T i ω = τ ω) :
    IsForetellable 𝓕 τ P := by
  choose u hu hann using fun i ↦ (hT i).exists_announces
  -- Every `v < τ ω` lies below some level `e j < τ ω`.
  obtain ⟨D, hD, hDt⟩ := TopologicalSpace.exists_countable_forall_lt_exists_mem_Ico (WithTop ι)
  obtain ⟨e, he⟩ := (hD.insert ⊥).exists_eq_range (insert_nonempty _ _)
  obtain ⟨ε, hε, hεsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero (ℕ × ℕ)
  choose m hm hP using fun i ↦
    exists_strictMono_measure_le (hT i).isStoppingTime (hu i) (hann i) e fun k ↦ hε (i, k)
  refine ⟨hτ, fun k ω ↦ ⨅ i, u i (m i k) ω, fun k ↦ .iInf' fun i ↦ hu i _, ?_⟩
  -- By the Borel-Cantelli lemma, almost surely `u i (m i k)` has reached every level `e j < T i`
  -- with `j ≤ k`, except for finitely many pairs `(i, k)`.
  have hBC := ae_finite_setOfPred_mem (μ := P)
    (s := fun p : ℕ × ℕ ↦ {ω | ∃ j ≤ p.2, e j < T p.1 ω ∧ u p.1 (m p.1 p.2) ω < e j})
    ((tsum_le_tsum fun p : ℕ × ℕ ↦ hP p.1 p.2).trans_lt
      (hεsum.trans ENNReal.one_lt_top)).ne
  filter_upwards [ae_all_iff.2 hann, hle, heq, hBC] with ω hω hleω ⟨i, hi⟩ hfin
  have hiInf (k : ℕ) : ⨅ i, u i (m i k) ω ≤ u i (m i k) ω := iInf_le _ i
  refine ⟨fun k l hkl ↦ iInf_mono fun i ↦ (hω i).monotone ((hm i).monotone hkl),
    fun k ↦ (hiInf k).trans (hi ▸ (hω i).le _),
    fun h0 k ↦ (hiInf k).trans_lt (hi ▸ (hω i).lt (hi ▸ h0) _), fun v hv ↦ ?_⟩
  obtain ⟨q, hqD, hvq, hqτ⟩ := hDt v _ hv
  obtain ⟨j, rfl⟩ : q ∈ range e := he ▸ mem_insert_of_mem _ hqD
  -- Beyond the finitely many exceptional pairs, all the `u i (m i k)` have reached the level `e j`.
  obtain ⟨K, hK⟩ := (hfin.image Prod.snd).bddAbove
  refine ⟨max j (K + 1), hvq.trans (le_iInf fun i ↦ ?_)⟩
  by_contra! hlt
  have := hK ⟨(i, max j (K + 1)), ⟨j, le_max_left _ _, hqτ.trans_le (hleω i), hlt⟩, rfl⟩
  exact absurd this (by simp)

/-- For a right-continuous filtration, a stopping time which is almost surely the attained infimum
of countably many foretellable times is foretellable. -/
theorem isForetellable_of_forall_le_of_exists_eq [SFinite P] {κ : Type*} [Countable κ]
    {T : κ → Ω → WithTop ι} (hT : ∀ k, IsForetellable 𝓕 (T k) P) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) (hle : ∀ᵐ ω ∂P, ∀ k, τ ω ≤ T k ω)
    (heq : ∀ᵐ ω ∂P, ∃ k, T k ω = τ ω) :
    IsForetellable 𝓕 τ P := by
  cases isEmpty_or_nonempty κ with
  | inl h =>
    exact ⟨hτ, fun _ _ ↦ (⊥ : ι), fun _ ↦ isStoppingTime_const 𝓕 ⊥,
      heq.mono fun _ ⟨k, _⟩ ↦ isEmptyElim k⟩
  | inr h =>
    obtain ⟨f, hf⟩ := exists_surjective_nat κ
    -- Replace `P` by a finite measure with the same null sets.
    rw [← ae_toFinite (μ := P)] at hle heq
    refine (isForetellable_of_forall_le_of_exists_eq_nat (P := P.toFinite)
      (fun i ↦ (hT (f i)).mono_ac (toFinite_absolutelyContinuous P)) hτ
      (hle.mono fun ω hω i ↦ hω (f i)) (heq.mono fun ω ⟨k, hk⟩ ↦ ?_)).mono_ac
        (absolutelyContinuous_toFinite P)
    obtain ⟨i, rfl⟩ := hf k
    exact ⟨i, hk⟩

/-- For a right-continuous filtration and foretellable times `σ` and `τ`, the restriction of `σ` to
the event `{σ < τ}`, equal to `⊤` elsewhere, is foretellable. -/
theorem IsForetellable.piecewise_lt_top [SFinite P] {σ τ : Ω → WithTop ι}
    [DecidablePred (· ∈ {ω | σ ω < τ ω})]
    (hσ : IsForetellable 𝓕 σ P) (hτ : IsForetellable 𝓕 τ P) :
    IsForetellable 𝓕 ({ω | σ ω < τ ω}.piecewise σ fun _ ↦ ⊤) P := by
  classical
  obtain ⟨ρ, hρ, hann⟩ := hτ.exists_announces
  have hσs := hσ.isStoppingTime
  -- Work on `{⊥ < τ}`, where `σ ≤ ρ n` implies `σ < τ`.
  have hA : MeasurableSet[𝓕 ⊥] {ω | (⊥ : ι) < τ ω} := hτ.isStoppingTime.measurableSet_gt ⊥
  have hlt : MeasurableSet[hσs.measurableSpace] {ω | σ ω < τ ω} := by
    simpa only [compl_ofPred, not_le] using
      (hτ.isStoppingTime.measurableSet_stopping_time_le hσs).compl
  refine isForetellable_of_forall_le_of_exists_eq
    (fun n ↦ (hσ.piecewise_le_top (hρ n)).piecewise_top hA) (hσs.piecewise_top hlt) ?_ ?_
  · filter_upwards [hann] with ω hω n
    by_cases h0 : (⊥ : WithTop ι) < τ ω
    · by_cases hn : σ ω ≤ ρ n ω
      · simp [Set.piecewise, hn, h0, hn.trans_lt (hω.lt h0 n)]
      · simp [Set.piecewise, hn]
    · simp [Set.piecewise, h0]
  · filter_upwards [hann] with ω hω
    by_cases h : σ ω < τ ω
    · obtain ⟨n, hn⟩ := hω.exists_le _ h
      exact ⟨n, by simp [Set.piecewise, h, hn, bot_le.trans_lt h]⟩
    · refine ⟨0, ?_⟩
      by_cases h0 : (⊥ : WithTop ι) < τ ω
      · have hn : ¬ σ ω ≤ ρ 0 ω := fun hn ↦ h (hn.trans_lt (hω.lt h0 0))
        simp [Set.piecewise, h, hn]
      · simp [Set.piecewise, h, h0]

end Infimum

end TauCeti
