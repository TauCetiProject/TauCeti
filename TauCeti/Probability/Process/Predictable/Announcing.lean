/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Time
public import TauCeti.Topology.Order.Announces
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Announcing sequences of stopping times

A sequence of stopping times `σ n` *announces* a random time `τ` if, at every `ω`, the times `σ n ω`
announce `τ ω` in the order-theoretic sense of `TauCeti.Announces`: the times are nondecreasing, at
most `τ ω`, strictly smaller than `τ ω` if `⊥ < τ ω`, and eventually reach every time `v < τ ω`. No
measure, completion or right continuity of the filtration is involved. This is the pointwise notion.
A stopping time which stopping times announce only almost surely is foretellable
(`TauCeti.IsForetellable`).

The time set is any preorder with a least element, and the results which use more say so. In
particular the notion makes sense on `ℕ`, where no sequence converges to a finite time from strictly
below: the constant sequence `t` announces `t + 1`. On a linear order with the order topology, if no
value `τ ω` covers another time, a sequence of stopping times announces `τ` if and only if at every
`ω` it is nondecreasing and converges to `τ ω`, strictly from below if `⊥ < τ ω`
(`TauCeti.isAnnouncingSequence_iff_tendsto`). The covering condition holds at every finite time of a
densely ordered index, and on `ℝ≥0` also at `⊤`.

## Main definitions

* `TauCeti.IsAnnouncingSequence 𝓕 σ τ`: the stopping times `σ n` announce `τ`.
* `TauCeti.HasAnnouncingSequence 𝓕 τ`: some sequence of stopping times announces `τ`.

## Main statements

* `TauCeti.IsAnnouncingSequence.isPredictableTime`: on a second-countable linear order with the
  order topology, an announced stopping time is predictable.
* `TauCeti.IsAnnouncingSequence.isStoppingTime_limit`: on a first-countable linear order with the
  order topology whose least element is a limit from the right, an announced random time is
  automatically a stopping time.
* `MeasureTheory.IsPredictableTime.isAnnouncingSequence_nat`: on `ℕ`, a predictable time `τ` is
  announced by the stopping times `min (τ - 1) n`.
* Times with announcing sequences are stable under pasting along events known at the least time;
  on a linear order, under minima and maxima; and on a conditionally complete linear order with a
  least element, under countable suprema.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IV, §2.
* S. Theodorakopoulos, *New proofs to measurable, predictable and optional section theorems*,
  arXiv:2310.13086v2, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/Announcing.lean` by Rémy Degenne, declarations
`IsAnnouncingSequence`, `IsAnnouncingSequence.isPredictableTime` and
`IsPredictableTime.isAnnouncingSequence_nat`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

section Preorder

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {τ η : Ω → WithTop ι}
  {σ ρ : ℕ → Ω → WithTop ι}

/-- The stopping times `σ n` of `𝓕` announce the random time `τ` at every `ω`. -/
structure IsAnnouncingSequence (𝓕 : Filtration ι mΩ) (σ : ℕ → Ω → WithTop ι)
    (τ : Ω → WithTop ι) : Prop where
  /-- Every approximant is a stopping time. -/
  isStoppingTime : ∀ n, IsStoppingTime 𝓕 (σ n)
  /-- At every `ω`, the approximants announce the value of the time. -/
  announces : ∀ ω, Announces (σ · ω) (τ ω)

/-- A random time has an announcing sequence if some sequence of stopping times announces it at
every `ω`. -/
def HasAnnouncingSequence (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι) : Prop :=
  ∃ σ, IsAnnouncingSequence 𝓕 σ τ

/-- A time has an announcing sequence if and only if some sequence of stopping times announces
it. -/
theorem hasAnnouncingSequence_iff :
    HasAnnouncingSequence 𝓕 τ ↔ ∃ σ, IsAnnouncingSequence 𝓕 σ τ :=
  Iff.rfl

/-- A sequence of deterministic times announcing `t` is an announcing sequence of the constant time
`t`. -/
theorem Announces.isAnnouncingSequence {u : ℕ → WithTop ι} {t : WithTop ι} (h : Announces u t) :
    IsAnnouncingSequence 𝓕 (fun n _ ↦ u n) (fun _ ↦ t) :=
  ⟨fun _ _ ↦ .const _, fun _ ↦ h⟩

namespace IsAnnouncingSequence

/-- A time announced by a given sequence has an announcing sequence. -/
theorem hasAnnouncingSequence (h : IsAnnouncingSequence 𝓕 σ τ) : HasAnnouncingSequence 𝓕 τ :=
  ⟨σ, h⟩

/-- An announcing sequence is nondecreasing at every `ω`. -/
theorem monotone (h : IsAnnouncingSequence 𝓕 σ τ) (ω : Ω) : Monotone (σ · ω) :=
  (h.announces ω).monotone

/-- An announcing sequence stays below the announced time. -/
theorem le (h : IsAnnouncingSequence 𝓕 σ τ) (n : ℕ) (ω : Ω) : σ n ω ≤ τ ω :=
  (h.announces ω).le n

/-- An announcing sequence stays strictly below the announced time `τ ω` where `⊥ < τ ω`. -/
theorem lt (h : IsAnnouncingSequence 𝓕 σ τ) (n : ℕ) (ω : Ω) (hω : ⊥ < τ ω) : σ n ω < τ ω :=
  (h.announces ω).lt hω n

/-- An announcing sequence takes no infinite value. -/
theorem ne_top (h : IsAnnouncingSequence 𝓕 σ τ) (n : ℕ) (ω : Ω) : σ n ω ≠ ⊤ := fun hσ ↦ by
  have hτ : ⊤ ≤ τ ω := hσ ▸ h.le n ω
  exact not_top_lt (hσ ▸ h.lt n ω ((WithTop.coe_lt_top (⊥ : ι)).trans_le hτ))

/-- Pasting announcing sequences along an event known at the least time announces the pasted
time. -/
theorem piecewise (hσ : IsAnnouncingSequence 𝓕 σ τ) (hρ : IsAnnouncingSequence 𝓕 ρ η)
    {s : Set Ω} [DecidablePred (· ∈ s)] (hs : MeasurableSet[𝓕 ⊥] s) :
    IsAnnouncingSequence 𝓕 (fun n ↦ s.piecewise (σ n) (ρ n)) (s.piecewise τ η) := by
  refine ⟨fun n ↦ (hσ.isStoppingTime n).piecewise_of_le (hρ.isStoppingTime n)
    (fun _ ↦ bot_le) (fun _ ↦ bot_le) hs, fun ω ↦ ?_⟩
  by_cases hω : ω ∈ s
  · simpa [hω] using hσ.announces ω
  · simpa [hω] using hρ.announces ω

end IsAnnouncingSequence

/-- Pasting along an event known at the least time preserves the existence of announcing
sequences. -/
theorem HasAnnouncingSequence.piecewise (hτ : HasAnnouncingSequence 𝓕 τ)
    (hη : HasAnnouncingSequence 𝓕 η) {s : Set Ω} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet[𝓕 ⊥] s) : HasAnnouncingSequence 𝓕 (s.piecewise τ η) := by
  obtain ⟨σ, hσ⟩ := hτ
  obtain ⟨ρ, hρ⟩ := hη
  exact (hσ.piecewise hρ hs).hasAnnouncingSequence

end Preorder

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {τ η : Ω → WithTop ι}
  {σ ρ : ℕ → Ω → WithTop ι}

namespace IsAnnouncingSequence

/-- The pointwise minima of two announcing sequences announce the minimum of the times. -/
theorem min (hσ : IsAnnouncingSequence 𝓕 σ τ) (hρ : IsAnnouncingSequence 𝓕 ρ η) :
    IsAnnouncingSequence 𝓕 (fun n ω ↦ min (σ n ω) (ρ n ω)) (fun ω ↦ min (τ ω) (η ω)) :=
  ⟨fun n ↦ (hσ.isStoppingTime n).min (hρ.isStoppingTime n),
    fun ω ↦ (hσ.announces ω).inf (hρ.announces ω)⟩

/-- The pointwise maxima of two announcing sequences announce the maximum of the times. -/
theorem max (hσ : IsAnnouncingSequence 𝓕 σ τ) (hρ : IsAnnouncingSequence 𝓕 ρ η) :
    IsAnnouncingSequence 𝓕 (fun n ω ↦ max (σ n ω) (ρ n ω)) (fun ω ↦ max (τ ω) (η ω)) :=
  ⟨fun n ↦ (hσ.isStoppingTime n).max (hρ.isStoppingTime n),
    fun ω ↦ (hσ.announces ω).sup (hρ.announces ω)⟩

end IsAnnouncingSequence

namespace HasAnnouncingSequence

/-- The minimum of two times with announcing sequences has an announcing sequence. -/
theorem min (hτ : HasAnnouncingSequence 𝓕 τ) (hη : HasAnnouncingSequence 𝓕 η) :
    HasAnnouncingSequence 𝓕 (fun ω ↦ min (τ ω) (η ω)) := by
  obtain ⟨σ, hσ⟩ := hτ
  obtain ⟨ρ, hρ⟩ := hη
  exact ⟨_, hσ.min hρ⟩

/-- The maximum of two times with announcing sequences has an announcing sequence. -/
theorem max (hτ : HasAnnouncingSequence 𝓕 τ) (hη : HasAnnouncingSequence 𝓕 η) :
    HasAnnouncingSequence 𝓕 (fun ω ↦ max (τ ω) (η ω)) := by
  obtain ⟨σ, hσ⟩ := hτ
  obtain ⟨ρ, hρ⟩ := hη
  exact ⟨_, hσ.max hρ⟩

/-- The supremum of a finite family of times with announcing sequences has an announcing
sequence. -/
theorem finsetSup {κ : Type*} {s : Finset κ} {θ : κ → Ω → WithTop ι}
    (hθ : ∀ i ∈ s, HasAnnouncingSequence 𝓕 (θ i)) :
    HasAnnouncingSequence 𝓕 (fun ω ↦ s.sup (θ · ω)) := by
  simpa only [← Finset.sup_apply] using
    Finset.sup_induction (p := HasAnnouncingSequence 𝓕)
      announces_bot.isAnnouncingSequence.hasAnnouncingSequence (fun _ h₁ _ h₂ ↦ h₁.max h₂) hθ

end HasAnnouncingSequence

end LinearOrder

section ConditionallyCompleteLattice

variable [ConditionallyCompleteLattice ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}
  {σ : ℕ → Ω → WithTop ι}

/-- An announced time `τ ω` which covers no other time is the supremum of its announcing sequence.
This includes every finite time of a densely ordered index, and also `⊤` on an index without a last
time, such as `ℝ≥0`. -/
theorem IsAnnouncingSequence.iSup_eq (h : IsAnnouncingSequence 𝓕 σ τ) {ω : Ω}
    (hω : ∀ a, ¬ a ⋖ τ ω) : ⨆ n, σ n ω = τ ω :=
  ((h.announces ω).isLUB hω).iSup_eq

end ConditionallyCompleteLattice

section ConditionallyComplete

variable [ConditionallyCompleteLinearOrderBot ι] {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}
  {σ : ℕ → Ω → WithTop ι}

/-- The diagonal maxima of announcing sequences of countably many times announce their supremum,
also where some of the times are infinite. -/
theorem IsAnnouncingSequence.iSup {θ : ℕ → Ω → WithTop ι} {a : ℕ → ℕ → Ω → WithTop ι}
    (ha : ∀ i, IsAnnouncingSequence 𝓕 (a i) (θ i)) :
    IsAnnouncingSequence 𝓕
      (fun n ω ↦ (Finset.range (n + 1)).sup (fun i ↦ a i n ω)) (fun ω ↦ ⨆ i, θ i ω) :=
  ⟨fun n ↦ Finset.isStoppingTime_sup _ fun i _ ↦ (ha i).isStoppingTime n,
    fun ω ↦ announces_of_isLUB (fun i ↦ (ha i).announces ω) isLUB_iSup⟩

/-- Countable suprema of times with announcing sequences have announcing sequences. -/
theorem HasAnnouncingSequence.iSup {κ : Sort*} [Countable κ] {θ : κ → Ω → WithTop ι}
    (hθ : ∀ i, HasAnnouncingSequence 𝓕 (θ i)) :
    HasAnnouncingSequence 𝓕 (fun ω ↦ ⨆ i, θ i ω) := by
  cases isEmpty_or_nonempty κ with
  | inl h =>
    simpa only [iSup_of_empty] using
      announces_bot.isAnnouncingSequence.hasAnnouncingSequence (𝓕 := 𝓕)
  | inr h =>
    obtain ⟨f, hf⟩ := exists_surjective_nat κ
    choose a ha using fun n ↦ hθ (f n)
    have he : (fun ω ↦ ⨆ n, θ (f n) ω) = (fun ω ↦ ⨆ i, θ i ω) :=
      funext fun ω ↦ hf.iSup_comp (fun i ↦ θ i ω)
    exact he ▸ (IsAnnouncingSequence.iSup ha).hasAnnouncingSequence

end ConditionallyComplete

section Topology

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι} {σ : ℕ → Ω → WithTop ι}

/-- If no value of `τ` covers another time, an announcing sequence of `τ` is a nondecreasing
sequence of stopping times which converges to `τ` at every `ω`, strictly from below where `⊥ < τ ω`.
This applies to every finite value on a densely ordered index, and to every value on `ℝ≥0`. -/
theorem isAnnouncingSequence_iff_tendsto (hτ : ∀ ω a, ¬ a ⋖ τ ω) :
    IsAnnouncingSequence 𝓕 σ τ ↔ (∀ n, IsStoppingTime 𝓕 (σ n)) ∧
      ∀ ω, Monotone (σ · ω) ∧ Tendsto (σ · ω) atTop (𝓝 (τ ω)) ∧
        (⊥ < τ ω → ∀ n, σ n ω < τ ω) := by
  simp only [← announces_iff_tendsto (hτ _)]
  exact ⟨fun h ↦ ⟨h.isStoppingTime, h.announces⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsAnnouncingSequence

/-- If the least time is a limit from the right, a random time announced by stopping times is a
stopping time, without right continuity of the filtration. If instead `b` covers `⊥`, the constant
sequence `⊥` announces every time with values in `{⊥, b}`. -/
theorem isStoppingTime_limit [FirstCountableTopology ι] [(𝓝[>] (⊥ : ι)).NeBot]
    (h : IsAnnouncingSequence 𝓕 σ τ) : IsStoppingTime 𝓕 τ := by
  intro t
  rcases eq_bot_or_bot_lt t with rfl | ht
  · have he : {ω | τ ω ≤ (⊥ : ι)} = ⋂ n, {ω | σ n ω ≤ (⊥ : ι)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hω n ↦ (h.le n ω).trans hω, fun hω ↦ not_lt.1 fun hτ ↦ ?_⟩
      -- Some time lies strictly between `⊥` and `τ ω`, and `σ · ω` reaches it.
      obtain ⟨v, hv, hvτ⟩ : ∃ v : ι, ⊥ < v ∧ (v : WithTop ι) < τ ω := by
        cases hτω : τ ω with
        | top =>
          obtain ⟨v, hv⟩ :=
            Filter.nonempty_of_mem (self_mem_nhdsWithin (a := (⊥ : ι)) (s := Ioi ⊥))
          exact ⟨v, hv, WithTop.coe_lt_top v⟩
        | coe s =>
          rw [hτω] at hτ
          obtain ⟨v, hv⟩ := Filter.nonempty_of_mem (Ioo_mem_nhdsGT (WithTop.coe_lt_coe.1 hτ))
          exact ⟨v, hv.1, WithTop.coe_lt_coe.2 hv.2⟩
      obtain ⟨n, hn⟩ := (h.announces ω).exists_le v hvτ
      exact (WithTop.coe_le_coe.1 (hn.trans (hω n))).not_gt hv
    rw [he]
    exact .iInter fun n ↦ h.isStoppingTime n ⊥
  · have he : {ω | τ ω ≤ t} = ⋂ n, {ω | σ n ω < t} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      rw [(h.announces ω).le_iff]
      refine or_iff_right_of_imp fun hτ n ↦ ?_
      exact ((h.le n ω).trans_eq hτ).trans_lt (WithTop.coe_lt_coe.2 ht)
    rw [he]
    exact .iInter fun n ↦ (h.isStoppingTime n).measurableSet_lt t

/-- A stopping time announced by stopping times is predictable. On `ℕ` the hypothesis that the time
is a stopping time does not follow from the existence of the sequence. No completeness of the
filtration is assumed. -/
theorem isPredictableTime [SecondCountableTopology ι] (h : IsAnnouncingSequence 𝓕 σ τ)
    (hτ : IsStoppingTime 𝓕 τ) : IsPredictableTime 𝓕 τ := by
  have heq : {p : ι × Ω | τ p.2 ≤ p.1} =
      univ ×ˢ {ω | τ ω ≤ (⊥ : ι)} ∪ ⋂ n, {p : ι × Ω | σ n p.2 < p.1} := by
    ext p
    simp [(h.announces p.2).le_iff]
  rw [isPredictableTime_iff, heq]
  exact (measurableSet_predictable_univ_prod (hτ ⊥)).union
    (.iInter fun n ↦ (h.isStoppingTime n).measurableSet_predictable_lt)

end IsAnnouncingSequence

namespace HasAnnouncingSequence

/-- If the least time is a limit from the right, a time with an announcing sequence is a stopping
time. -/
theorem isStoppingTime [FirstCountableTopology ι] [(𝓝[>] (⊥ : ι)).NeBot]
    (h : HasAnnouncingSequence 𝓕 τ) : IsStoppingTime 𝓕 τ := by
  obtain ⟨σ, hσ⟩ := h
  exact hσ.isStoppingTime_limit

/-- A stopping time with an announcing sequence is predictable. -/
theorem isPredictableTime [SecondCountableTopology ι] (h : HasAnnouncingSequence 𝓕 τ)
    (hτ : IsStoppingTime 𝓕 τ) : IsPredictableTime 𝓕 τ := by
  obtain ⟨σ, hσ⟩ := h
  exact hσ.isPredictableTime hτ

/-- A deterministic time with a countable neighborhood basis in `WithTop ι` has an announcing
sequence. In particular every deterministic time has one if `WithTop ι` is first-countable. -/
-- Simplify before coercions to `WithTop ℝ≥0` are rewritten to coercions to `ENNReal`.
@[simp↓]
theorem const (t : WithTop ι) [(𝓝 t).IsCountablyGenerated] :
    HasAnnouncingSequence 𝓕 (fun _ ↦ t) :=
  let ⟨_, hu⟩ := exists_announces t
  hu.isAnnouncingSequence.hasAnnouncingSequence

/-- The infimum of a finite family of times with announcing sequences has an announcing sequence,
if `⊤`, the infimum of the empty family, has a countable neighborhood basis. -/
theorem finsetInf [(𝓝 (⊤ : WithTop ι)).IsCountablyGenerated] {κ : Type*} {s : Finset κ}
    {θ : κ → Ω → WithTop ι} (hθ : ∀ i ∈ s, HasAnnouncingSequence 𝓕 (θ i)) :
    HasAnnouncingSequence 𝓕 (fun ω ↦ s.inf (θ · ω)) := by
  simpa only [← Finset.inf_apply] using
    Finset.inf_induction (p := HasAnnouncingSequence 𝓕) (const ⊤)
      (fun _ h₁ _ h₂ ↦ h₁.min h₂) hθ

end HasAnnouncingSequence

end Topology

end TauCeti

/-- On `ℕ`, a predictable time `τ` is announced by the stopping times `min (τ - 1) n`. No
assumption on the filtration is needed. -/
theorem MeasureTheory.IsPredictableTime.isAnnouncingSequence_nat {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}
    (hτ : IsPredictableTime 𝓕 τ) :
    TauCeti.IsAnnouncingSequence 𝓕 (fun n ω ↦ Min.min (τ ω - 1) (WithTop.some n)) τ :=
  ⟨hτ.isStoppingTime_min_sub_one, fun ω ↦ TauCeti.announces_min_sub_one (τ ω)⟩
