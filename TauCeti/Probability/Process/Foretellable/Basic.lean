/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.Predictable.StoppingTime
public import TauCeti.Topology.Order.Announces
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Foretellable stopping times

A stopping time `τ` of a filtration `𝓕` indexed by a linear order with a least element is
*foretellable* for a measure `P` if there are stopping times `σ n` such that, for `P`-almost every
`ω`, the sequence `σ · ω` announces `τ ω` in the sense of `TauCeti.Announces`: it is nondecreasing,
strictly below `τ ω` if `τ ω ≠ ⊥`, and eventually above every time `v < τ ω`. No convergence to
`τ ω` is required, so the notion is meaningful on every index: on `ℕ`, the time `t + 1` is announced
by the constant sequence `t`.

The class of foretellable times contains the deterministic times, and is stable under minima,
maxima, countable suprema, and pasting along events known at the initial time. An event `A` known at
time `s` gives the foretellable time equal to `d > s` on `A` and to `⊤` elsewhere. When the
filtration is complete, the announcing sequence can be chosen to announce `τ ω` for every `ω`, and
then the stochastic interval `[[τ, ∞[[` is a predictable set.

On `ℝ≥0`, the sequences of `TauCeti.IsAnnouncingSequence` are exactly the sequences of stopping
times which announce at every `ω` (`TauCeti.isAnnouncingSequence_iff_announces`).

## Main definitions

* `TauCeti.IsForetellable 𝓕 τ P`: `τ` is a stopping time which is `P`-almost surely announced by a
  sequence of stopping times.

## Main statements

* `TauCeti.IsForetellable.congr_ae`: a stopping time almost surely equal to a foretellable time is
  foretellable.
* `TauCeti.IsForetellable.exists_monotone`: the announcing sequence can be chosen nondecreasing and
  below `τ` at every `ω`.
* `TauCeti.IsForetellable.min`, `TauCeti.IsForetellable.max`, `TauCeti.IsForetellable.iSup`,
  `TauCeti.IsForetellable.piecewise`: stability properties.
* `TauCeti.isForetellable_const`, `TauCeti.isForetellable_piecewise_const`: deterministic times, and
  times taking two values according to an event known strictly before both.
* `TauCeti.IsForetellable.exists_forall_announces`: for a complete filtration, some sequence of
  stopping times announces `τ` at every `ω`.
* `TauCeti.IsForetellable.measurableSet_predictable_le`: for a complete filtration, the stochastic
  interval `[[τ, ∞[[` of a foretellable time is predictable.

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
  refine ⟨fun n ω ↦ min ((Finset.range (n + 1)).sup fun i ↦ σ i ω) (τ ω),
    fun n ↦ (Finset.isStoppingTime_sup _ fun i _ ↦ hσ i).min hτ.isStoppingTime,
    fun ω n m hnm ↦ min_le_min_right _ (Finset.sup_mono (Finset.range_mono (by lia))),
    fun n ω ↦ min_le_right _ _, ?_⟩
  filter_upwards [hann] with ω hω
  convert hω using 2 with n
  have hsup : ((Finset.range (n + 1)).sup fun i ↦ σ i ω) = σ n ω :=
    le_antisymm (Finset.sup_le fun i hi ↦ hω.monotone (by simpa [Nat.lt_succ_iff] using hi))
      (Finset.le_sup (f := fun i ↦ σ i ω) (Finset.self_mem_range_succ n))
  rw [hsup, min_eq_left (hω.le n)]

end LinearOrder

/-- The supremum of countably many foretellable times is foretellable. -/
protected theorem iSup [ConditionallyCompleteLinearOrderBot ι] {𝓕 : Filtration ι mΩ} {κ : Type*}
    [Countable κ] {τ : κ → Ω → WithTop ι} (hτ : ∀ k, IsForetellable 𝓕 (τ k) P) :
    IsForetellable 𝓕 (fun ω ↦ ⨆ k, τ k ω) P := by
  refine ⟨.iSup fun k ↦ (hτ k).isStoppingTime, ?_⟩
  cases isEmpty_or_nonempty κ with
  | inl h =>
    exact ⟨fun _ _ ↦ (⊥ : ι), fun _ ↦ isStoppingTime_const 𝓕 ⊥,
      .of_forall fun ω ↦ by simpa using announces_bot (α := WithTop ι)⟩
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
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- Let `A` be an event known at time `s`. The random time equal to `a > s` on `A` and to `b > s`
elsewhere is foretellable. -/
theorem isForetellable_piecewise_const {s : ι} {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[𝓕 s] A) {a b : WithTop ι} (ha : s < a) (hb : s < b) :
    IsForetellable 𝓕 (A.piecewise (fun _ ↦ a) (fun _ ↦ b)) P := by
  -- The two values are announced by deterministic times, which can be taken after `s`.
  have hconst (c : WithTop ι) : IsStoppingTime 𝓕 fun _ ↦ c := by
    cases c with
    | top => exact isStoppingTime_top 𝓕
    | coe c => exact isStoppingTime_const 𝓕 c
  obtain ⟨u, hu⟩ := exists_announces a
  obtain ⟨v, hv⟩ := exists_announces b
  refine ⟨(hconst a).piecewise_of_le (hconst b) (fun _ ↦ ha.le) (fun _ ↦ hb.le) hA,
    fun n ↦ A.piecewise (fun _ ↦ s ⊔ u n) (fun _ ↦ s ⊔ v n), fun n ↦
    (hconst _).piecewise_of_le (hconst _) (fun _ ↦ le_sup_left) (fun _ ↦ le_sup_left) hA,
    .of_forall fun ω ↦ ?_⟩
  by_cases hω : ω ∈ A
  · simpa [hω] using hu.const_sup ha
  · simpa [hω] using hv.const_sup hb

/-- Deterministic times are foretellable. -/
theorem isForetellable_const (t : WithTop ι) : IsForetellable 𝓕 (fun _ ↦ t) P := by
  classical
  rcases eq_bot_or_bot_lt t with rfl | ht
  · exact ⟨isStoppingTime_const 𝓕 ⊥, fun _ _ ↦ ⊥, fun _ ↦ isStoppingTime_const 𝓕 ⊥,
      .of_forall fun _ ↦ announces_bot⟩
  · simpa using isForetellable_piecewise_const (P := P) (𝓕 := 𝓕) (s := ⊥) MeasurableSet.univ ht ht

/-- The restriction of a foretellable time to an event known at the initial time, equal to `⊤`
outside the event, is foretellable. -/
theorem IsForetellable.piecewise_top {τ : Ω → WithTop ι} (hτ : IsForetellable 𝓕 τ P) {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet[𝓕 ⊥] A) :
    IsForetellable 𝓕 (A.piecewise τ fun _ ↦ ⊤) P :=
  hτ.piecewise (isForetellable_const ⊤) hA

/-- For a complete filtration, a foretellable time is announced at every `ω`, and not only almost
surely, by some sequence of stopping times. -/
theorem IsForetellable.exists_forall_announces [𝓕.IsComplete P] {τ : Ω → WithTop ι}
    (hτ : IsForetellable 𝓕 τ P) :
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

/-- If stopping times `σ n` announce a stopping time `τ` at every `ω`, then the stochastic interval
`[[τ, ∞[[` is predictable. On `ℕ` the hypothesis that `τ` is a stopping time does not follow from
the existence of the sequence. -/
theorem _root_.MeasureTheory.IsStoppingTime.measurableSet_predictable_le_of_announces
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) {σ : ℕ → Ω → WithTop ι}
    (hσ : ∀ n, IsStoppingTime 𝓕 (σ n)) (h : ∀ ω, Announces (σ · ω) (τ ω)) :
    MeasurableSet[𝓕.predictable] {p : ι × Ω | τ p.2 ≤ p.1} := by
  have heq : {p : ι × Ω | τ p.2 ≤ p.1} =
      univ ×ˢ {ω | τ ω ≤ (⊥ : ι)} ∪ ⋂ n, {p : ι × Ω | σ n p.2 < p.1} := by
    ext p
    simp [(h p.2).le_iff]
  rw [heq]
  exact (measurableSet_predictable_univ_prod (hτ ⊥)).union
    (.iInter fun n ↦ (hσ n).measurableSet_predictable_lt)

/-- For a complete filtration, the stochastic interval `[[τ, ∞[[` of a foretellable time `τ` is
predictable. -/
theorem IsForetellable.measurableSet_predictable_le [𝓕.IsComplete P] {τ : Ω → WithTop ι}
    (hτ : IsForetellable 𝓕 τ P) : MeasurableSet[𝓕.predictable] {p : ι × Ω | τ p.2 ≤ p.1} :=
  let ⟨_, hσ, h⟩ := hτ.exists_forall_announces
  hτ.isStoppingTime.measurableSet_predictable_le_of_announces hσ h

end Deterministic

section NNReal

variable {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0}

/-- On `ℝ≥0`, a pointwise announcing sequence is a sequence of stopping times which announces the
time at every `ω`. -/
theorem isAnnouncingSequence_iff_announces :
    IsAnnouncingSequence 𝓕 σ τ ↔
      (∀ n, IsStoppingTime 𝓕 (σ n)) ∧ ∀ ω, Announces (σ · ω) (τ ω) := by
  simp only [announces_iff_tendsto]
  exact ⟨fun h ↦ ⟨h.isStoppingTime, fun ω ↦ ⟨h.monotone ω, h.tendsto ω, fun hω n ↦ h.lt n ω hω⟩⟩,
    fun ⟨h, h'⟩ ↦ ⟨h, fun ω ↦ (h' ω).1, fun ω ↦ (h' ω).2.1, fun n ω hω ↦ (h' ω).2.2 hω n⟩⟩

/-- A time on `ℝ≥0` with a pointwise announcing sequence is foretellable for every measure. -/
theorem IsPredictableTime.isForetellable (h : IsPredictableTime 𝓕 τ) : IsForetellable 𝓕 τ P :=
  let ⟨σ, hσ⟩ := isPredictableTime_iff.1 h
  ⟨h.isStoppingTime, σ, hσ.isStoppingTime,
    .of_forall (isAnnouncingSequence_iff_announces.1 hσ).2⟩

end NNReal

end TauCeti
