/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Announcing
public import TauCeti.Topology.Order.Announces
import Mathlib.Order.PartialSups
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Process.Stopping

/-!
# Foretellable stopping times

A stopping time `τ` of a filtration `𝓕` indexed by a linear order with a least element is
*foretellable* for a measure `P` if there are stopping times `σ n` such that, for `P`-almost every
`ω`, the sequence `σ · ω` announces `τ ω` in the sense of `TauCeti.Announces`: it is nondecreasing,
strictly below `τ ω` if `τ ω ≠ ⊥`, and eventually reaches every time `v < τ ω`, i.e. `v ≤ σ n ω` for
large `n`. No convergence to `τ ω` is required, so the notion is meaningful on every index: on `ℕ`,
the time `t + 1` is announced by the constant sequence `t`.

The class of foretellable times is stable under minima, maxima, countable suprema (on a
conditionally complete index), and pasting along events known at the initial time. Two foretellable
times strictly after `s` can also be pasted along an event known at time `s`.

The other results assume that the index has the order topology, and a countability property. The
deterministic time `t` is foretellable if `t` has a countable neighborhood basis in `WithTop ι`.
This can fail: on the countable ordinals, no sequence announces `⊤`. When the filtration is
complete and `WithTop ι` is first-countable, the announcing sequence can be chosen to announce `τ ω`
for every `ω`. When `ι` is second-countable, `WithTop ι` is first-countable, a foretellable time `σ`
can be restricted to the event `{σ ≤ ρ}` for any stopping time `ρ`, and for a complete filtration a
foretellable time `τ` is predictable: the stochastic interval `[[τ, ∞[[` is a predictable set.

## Main definitions

* `TauCeti.IsForetellable 𝓕 τ P`: `τ` is a stopping time which is `P`-almost surely announced by a
  sequence of stopping times.

## Main statements

* `MeasureTheory.IsStoppingTime.tendsto_measure_lt_and_lt_of_announces`: for a finite measure, the
  measure of the event that the `n`-th announcing time is before a time `T` while the announced time
  is after `T` tends to `0`.
* `TauCeti.IsForetellable.congr_ae`: a stopping time almost surely equal to a foretellable time is
  foretellable.
* `TauCeti.IsForetellable.exists_monotone`: the announcing sequence can be chosen nondecreasing and
  below `τ` at every `ω`.
* `TauCeti.IsForetellable.min`, `TauCeti.IsForetellable.max`, `TauCeti.IsForetellable.iSup`,
  `TauCeti.IsForetellable.piecewise`, `TauCeti.IsForetellable.piecewise_of_lt`: stability
  properties.
* `TauCeti.isForetellable_const`, `TauCeti.isForetellable_piecewise_const`: deterministic times, and
  times taking two values according to an event known strictly before both, are foretellable if
  their values have countable neighborhood bases in `WithTop ι`.
* `TauCeti.IsForetellable.restrict_le`: on a second-countable index, the restriction of a
  foretellable time `σ` to the event `{σ ≤ ρ}`, for a stopping time `ρ`, is foretellable.
* `TauCeti.IsForetellable.exists_forall_announces`: for a complete filtration, if `WithTop ι` is
  first-countable, some sequence of stopping times announces `τ` at every `ω`.
* `TauCeti.IsForetellable.isPredictableTime`: for a complete filtration on a second-countable index,
  a foretellable time is predictable.
* `TauCeti.IsAnnouncingSequence.isForetellable`: a time on `ℝ≥0` with a pointwise announcing
  sequence is foretellable.
* `MeasureTheory.IsPredictableTime.isForetellable_nat`: on `ℕ`, every predictable time is
  foretellable.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IV, §2.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, Chapter IV.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace TauCeti

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}

/-- A random time `τ` is *foretellable* for the filtration `𝓕` and the measure `P` if it is a
stopping time and some sequence of stopping times announces it `P`-almost surely. -/
structure IsForetellable [Preorder ι] [OrderBot ι] (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι)
    (P : Measure Ω) : Prop where
  /-- A foretellable time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 τ
  /-- A foretellable time is almost surely announced by a sequence of stopping times. -/
  exists_announces : ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime 𝓕 (σ n)) ∧
    ∀ᵐ ω ∂P, Announces (σ · ω) (τ ω)

namespace IsForetellable

section Preorder

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {τ σ : Ω → WithTop ι}

/-- Being foretellable only depends on the null sets of the measure, and passes to measures with
more null sets. -/
theorem mono_ac (h : IsForetellable 𝓕 τ P) (hQP : Q ≪ P) : IsForetellable 𝓕 τ Q :=
  ⟨h.isStoppingTime, h.exists_announces.imp fun _ ⟨hσ, hτ⟩ ↦ ⟨hσ, hQP.ae_le hτ⟩⟩

/-- A stopping time almost surely equal to a foretellable time is foretellable. -/
theorem congr_ae (h : IsForetellable 𝓕 τ P) (hσ : IsStoppingTime 𝓕 σ) (hστ : σ =ᵐ[P] τ) :
    IsForetellable 𝓕 σ P := by
  obtain ⟨ρ, hρ, hann⟩ := h.exists_announces
  refine ⟨hσ, ρ, hρ, ?_⟩
  filter_upwards [hann, hστ] with ω h1 h2 using h2 ▸ h1

/-- Pasting two foretellable times along an event known at the initial time gives a foretellable
time. -/
theorem piecewise (hτ : IsForetellable 𝓕 τ P) (hσ : IsForetellable 𝓕 σ P) {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet[𝓕 ⊥] A) :
    IsForetellable 𝓕 (A.piecewise τ σ) P := by
  obtain ⟨α, hα, hατ⟩ := hτ.exists_announces
  obtain ⟨β, hβ, hβσ⟩ := hσ.exists_announces
  refine ⟨hτ.isStoppingTime.piecewise_of_le hσ.isStoppingTime (fun _ ↦ bot_le)
    (fun _ ↦ bot_le) hA, fun n ↦ A.piecewise (α n) (β n), fun n ↦
    (hα n).piecewise_of_le (hβ n) (fun _ ↦ bot_le) (fun _ ↦ bot_le) hA, ?_⟩
  filter_upwards [hατ, hβσ] with ω h1 h2
  by_cases hω : ω ∈ A <;> simpa [hω]

end Preorder

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {τ σ : Ω → WithTop ι}

/-- The minimum of two foretellable times is foretellable. -/
protected theorem min (hτ : IsForetellable 𝓕 τ P) (hσ : IsForetellable 𝓕 σ P) :
    IsForetellable 𝓕 (fun ω ↦ min (τ ω) (σ ω)) P := by
  obtain ⟨α, hα, hατ⟩ := hτ.exists_announces
  obtain ⟨β, hβ, hβσ⟩ := hσ.exists_announces
  refine ⟨hτ.isStoppingTime.min hσ.isStoppingTime, fun n ω ↦ min (α n ω) (β n ω),
    fun n ↦ (hα n).min (hβ n), ?_⟩
  filter_upwards [hατ, hβσ] with ω h1 h2 using h1.inf h2

/-- The maximum of two foretellable times is foretellable. -/
protected theorem max (hτ : IsForetellable 𝓕 τ P) (hσ : IsForetellable 𝓕 σ P) :
    IsForetellable 𝓕 (fun ω ↦ max (τ ω) (σ ω)) P := by
  obtain ⟨α, hα, hατ⟩ := hτ.exists_announces
  obtain ⟨β, hβ, hβσ⟩ := hσ.exists_announces
  refine ⟨hτ.isStoppingTime.max hσ.isStoppingTime, fun n ω ↦ max (α n ω) (β n ω),
    fun n ↦ (hα n).max (hβ n), ?_⟩
  filter_upwards [hατ, hβσ] with ω h1 h2 using h1.sup h2

/-- The announcing sequence of a foretellable time can be chosen nondecreasing and below the time at
every `ω`, and not only almost surely. -/
theorem exists_monotone (hτ : IsForetellable 𝓕 τ P) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime 𝓕 (σ n)) ∧ (∀ ω, Monotone (σ · ω)) ∧
      (∀ n, σ n ≤ τ) ∧ ∀ᵐ ω ∂P, Announces (σ · ω) (τ ω) := by
  obtain ⟨σ, hσ, hann⟩ := hτ.exists_announces
  -- Take running maxima, capped by `τ`.
  refine ⟨fun n ω ↦ min (partialSups (σ · ω) n) (τ ω), fun n ↦ ?_,
    fun ω ↦ (partialSups (σ · ω)).monotone.min monotone_const, fun n ω ↦ min_le_right _ _, ?_⟩
  · simp only [partialSups_eq_sup_range]
    exact (Finset.isStoppingTime_sup _ fun i _ ↦ hσ i).min hτ.isStoppingTime
  · filter_upwards [hann] with ω hω
    simpa only [hω.monotone.partialSups_eq, min_eq_left (hω.le _)] using hω

/-- Let `τ` and `σ` be foretellable times strictly after `s`. Pasting them along an event known at
time `s` gives a foretellable time. -/
theorem piecewise_of_lt (hτ : IsForetellable 𝓕 τ P) (hσ : IsForetellable 𝓕 σ P) {s : ι}
    (hsτ : ∀ ω, s < τ ω) (hsσ : ∀ ω, s < σ ω) {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[𝓕 s] A) : IsForetellable 𝓕 (A.piecewise τ σ) P := by
  obtain ⟨α, hα, hατ⟩ := hτ.exists_announces
  obtain ⟨β, hβ, hβσ⟩ := hσ.exists_announces
  -- The announcing sequences can be raised to `s`, so that `A` is known at their times.
  refine ⟨hτ.isStoppingTime.piecewise_of_le hσ.isStoppingTime (fun ω ↦ (hsτ ω).le)
    (fun ω ↦ (hsσ ω).le) hA,
    fun n ↦ A.piecewise (fun ω ↦ max ↑s (α n ω)) (fun ω ↦ max ↑s (β n ω)), fun n ↦
    ((isStoppingTime_const 𝓕 s).max (hα n)).piecewise_of_le
      ((isStoppingTime_const 𝓕 s).max (hβ n)) (fun _ ↦ le_max_left _ _)
      (fun _ ↦ le_max_left _ _) hA, ?_⟩
  filter_upwards [hατ, hβσ] with ω h1 h2
  by_cases hω : ω ∈ A
  · simpa [hω] using h1.const_sup (hsτ ω)
  · simpa [hω] using h2.const_sup (hsσ ω)

end LinearOrder

/-- The supremum of countably many foretellable times is foretellable. -/
protected theorem iSup [ConditionallyCompleteLinearOrderBot ι] {𝓕 : Filtration ι mΩ} {κ : Type*}
    [Countable κ] {τ : κ → Ω → WithTop ι} (hτ : ∀ k, IsForetellable 𝓕 (τ k) P) :
    IsForetellable 𝓕 (fun ω ↦ ⨆ k, τ k ω) P := by
  refine ⟨.iSup fun k ↦ (hτ k).isStoppingTime, ?_⟩
  cases isEmpty_or_nonempty κ with
  | inl h =>
    exact ⟨fun _ _ ↦ (⊥ : ι), fun _ ↦ isStoppingTime_const 𝓕 ⊥,
      .of_forall fun ω ↦ by simp⟩
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat κ
    choose σ hσ hann using fun i ↦ (hτ (e i)).exists_announces
    refine ⟨fun n ω ↦ (Finset.range (n + 1)).sup fun i ↦ σ i n ω,
      fun n ↦ Finset.isStoppingTime_sup _ fun i _ ↦ hσ i n, ?_⟩
    filter_upwards [ae_all_iff.2 hann] with ω hω
    exact announces_of_isLUB hω (he.iSup_comp (fun k ↦ τ k ω) ▸ isLUB_iSup)

end IsForetellable

section Deterministic

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ}

/-- For a finite measure, if stopping times `σ k` almost surely announce a stopping time `τ`, then
the measure of the event that `σ k` is before a time `T` while `τ` is after `T` tends to `0`. -/
theorem _root_.MeasureTheory.IsStoppingTime.tendsto_measure_lt_and_lt_of_announces
    [FirstCountableTopology ι] [IsFiniteMeasure P] {τ : Ω → WithTop ι}
    {σ : ℕ → Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (hσ : ∀ k, IsStoppingTime 𝓕 (σ k))
    (h : ∀ᵐ ω ∂P, Announces (σ · ω) (τ ω)) (T : ι) :
    Tendsto (fun k ↦ P {ω | σ k ω < T ∧ (T : WithTop ι) < τ ω}) atTop (𝓝 0) := by
  simpa only [compl_compl] using tendsto_measure_compl_of_ae_eventually_mem
    (G := fun k ↦ {ω | σ k ω < T ∧ (T : WithTop ι) < τ ω}ᶜ)
    (.of_forall fun k ↦ ((𝓕.le _ _ ((hσ k).measurableSet_lt T)).inter
      (𝓕.le _ _ (hτ.measurableSet_gt T))).compl.nullMeasurableSet)
    (h.mono fun ω h ↦ by
      by_cases hω : (T : WithTop ι) < τ ω
      · filter_upwards [h.eventually_le hω] with k hk hmem using hmem.1.not_ge hk
      · exact .of_forall fun _ hmem ↦ hω hmem.2)

/-- A deterministic time with a countable neighborhood basis is foretellable. In particular, every
deterministic time is foretellable on a second-countable index. -/
-- Simplify before coercions to `WithTop ℝ≥0` are rewritten to coercions to `ENNReal`.
@[simp↓]
theorem isForetellable_const (t : WithTop ι) [(𝓝 t).IsCountablyGenerated] :
    IsForetellable 𝓕 (fun _ ↦ t) P :=
  let ⟨u, hu⟩ := exists_announces t
  ⟨fun _ ↦ .const _, fun n _ ↦ u n, fun _ _ ↦ .const _, .of_forall fun _ ↦ hu⟩

/-- Let `A` be an event known at time `s`. The random time equal to `a > s` on `A` and to `b > s`
elsewhere is foretellable, if `a` and `b` have countable neighborhood bases. -/
theorem isForetellable_piecewise_const {s : ι} {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[𝓕 s] A) {a b : WithTop ι} [(𝓝 a).IsCountablyGenerated]
    [(𝓝 b).IsCountablyGenerated] (ha : s < a) (hb : s < b) :
    IsForetellable 𝓕 (A.piecewise (fun _ ↦ a) (fun _ ↦ b)) P :=
  (isForetellable_const a).piecewise_of_lt (isForetellable_const b) (fun _ ↦ ha) (fun _ ↦ hb) hA

/-- The restriction of a foretellable time to an event known at the initial time, equal to `⊤`
outside the event, is foretellable if `⊤` has a countable neighborhood basis. -/
theorem IsForetellable.piecewise_top [(𝓝 (⊤ : WithTop ι)).IsCountablyGenerated]
    {τ : Ω → WithTop ι} (hτ : IsForetellable 𝓕 τ P) {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[𝓕 ⊥] A) :
    IsForetellable 𝓕 (A.piecewise τ fun _ ↦ ⊤) P :=
  hτ.piecewise (isForetellable_const ⊤) hA

/-- The restriction of a foretellable time `σ` to the event `{σ ≤ ρ}`, equal to `⊤` elsewhere, is
foretellable for every stopping time `ρ`. -/
theorem IsForetellable.restrict_le [SecondCountableTopology ι] {σ ρ : Ω → WithTop ι}
    [DecidablePred (· ∈ {ω | σ ω ≤ ρ ω})] (hσ : IsForetellable 𝓕 σ P)
    (hρ : IsStoppingTime 𝓕 ρ) :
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
  have hcn (n : ℕ) : IsStoppingTime 𝓕 fun _ ↦ c n := fun _ ↦ .const _
  refine ⟨fun n ↦ (G n).piecewise (α n) fun ω ↦ max (α n ω) (c n), fun n ↦
    (hα n).piecewise ((hα n).max (hcn n)) (hG n)
      ((hα n).measurableSpace_mono ((hα n).max (hcn n)) (fun _ ↦ le_max_left _ _) _ (hG n)), ?_⟩
  filter_upwards [hασ] with ω hω
  by_cases hle : σ ω ≤ ρ ω
  · have hmem (n : ℕ) : ω ∈ G n := by
      rcases eq_bot_or_bot_lt (σ ω) with h0 | h0
      · exact Or.inl h0.le
      · exact Or.inr (not_le.2 ((hω.lt h0 n).trans_le hle))
    simpa only [piecewise_eq_of_mem _ _ _ (hmem _),
      piecewise_eq_of_mem {ω | σ ω ≤ ρ ω} _ _ hle] using hω
  · have hlt : ρ ω < σ ω := not_le.1 hle
    -- Since `σ ω ≠ ⊥`, the sequence follows `α n ω` exactly while `α n ω < ρ ω`.
    have hmem (n : ℕ) : ω ∈ G n ↔ α n ω < ρ ω := by
      simp only [G, mem_union, mem_compl_iff, mem_ofPred_eq, WithTop.coe_bot, not_le,
        (bot_le.trans_lt hlt).not_ge, false_or]
    rw [piecewise_eq_of_notMem {ω | σ ω ≤ ρ ω} _ _ hle]
    simpa only [Set.piecewise, hmem] using hω.ite_lt_sup hc le_top hlt

/-- For a complete filtration, a foretellable time is announced at every `ω`, and not only almost
surely, by some sequence of stopping times, if `WithTop ι` is first-countable. -/
theorem IsForetellable.exists_forall_announces [FirstCountableTopology (WithTop ι)]
    [𝓕.IsComplete P] {τ : Ω → WithTop ι} (hτ : IsForetellable 𝓕 τ P) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime 𝓕 (σ n)) ∧ ∀ ω, Announces (σ · ω) (τ ω) := by
  classical
  obtain ⟨σ, hσ, hann⟩ := hτ.exists_announces
  -- On the exceptional null set, use any sequence of times announcing the value of `τ`.
  choose u hu using fun ω ↦ TauCeti.exists_announces (τ ω)
  refine ⟨fun n ω ↦ if Announces (σ · ω) (τ ω) then σ n ω else u ω n, fun n ↦
    (hσ n).congr_ae (μ := P) (hann.mono fun ω hω ↦ ite_eq_left hω), fun ω ↦ ?_⟩
  by_cases h : Announces (σ · ω) (τ ω)
  · simpa only [ite_eq_left h] using h
  · simpa only [ite_eq_right h] using hu ω

/-- For a complete filtration, a foretellable time is predictable. -/
theorem IsForetellable.isPredictableTime [SecondCountableTopology ι] [𝓕.IsComplete P]
    {τ : Ω → WithTop ι} (hτ : IsForetellable 𝓕 τ P) : IsPredictableTime 𝓕 τ :=
  let ⟨_, hσ, h⟩ := hτ.exists_forall_announces
  hτ.isStoppingTime.isPredictableTime_of_announces hσ h

end Deterministic

section NNReal

variable {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0}

/-- A time on `ℝ≥0` with a pointwise announcing sequence is foretellable for every measure. -/
theorem IsAnnouncingSequence.isForetellable (h : IsAnnouncingSequence 𝓕 σ τ) :
    IsForetellable 𝓕 τ P :=
  ⟨h.isStoppingTime_limit, σ, h.isStoppingTime,
    .of_forall (isAnnouncingSequence_iff_announces.1 h).2⟩

end NNReal

/-- **On `ℕ`, every predictable time is foretellable**, for every measure: `τ` is announced by the
stopping times `min (τ - 1) n`. -/
theorem _root_.MeasureTheory.IsPredictableTime.isForetellable_nat {𝓕 : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsPredictableTime 𝓕 τ) : IsForetellable 𝓕 τ P :=
  ⟨hτ.isStoppingTime, fun n ω ↦ min (τ ω - 1) (WithTop.some n), hτ.isStoppingTime_min_sub_one,
    .of_forall fun ω ↦ announces_min_sub_one (τ ω)⟩

end TauCeti
