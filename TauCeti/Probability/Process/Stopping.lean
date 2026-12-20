/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.Data.Finset.Ceil
public import TauCeti.Topology.Order.Cadlag
public import TauCeti.Topology.Order.DenseSet
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Stopping times and stopped paths

A stopping time remains a stopping time for a larger filtration. This transports stopping
arguments and localizing sequences when augmenting a filtration. Finite suprema preserve
the stopping-time property, as does gluing two stopping times along an event measurable in both
stopping σ-algebras (`MeasureTheory.IsStoppingTime.piecewise`); in particular, restricting a
stopping time to an event known at that time by setting it to `⊤` outside (`piecewise_top`) yields
a stopping time. When the filtration is trivial at a time `i`, a stopping time is at most `i`
either everywhere or nowhere (`MeasureTheory.IsStoppingTime.forall_le_or_forall_not_le_of_eq_bot`).
For a stopping time with values in `WithTop ℕ`, the events `{τ = t}` and
`{τ ≤ t}` at a natural time `t` are known at time `t`
(`MeasureTheory.IsStoppingTime.measurableSet_le_natCast`), and under a probability measure
`P(τ > t) = 1 - P(τ ≤ t)`.

Stopping preserves path continuity, right continuity at each time, and the càdlàg property globally
(`IsCadlag.stoppedProcess`), including when the stopping time is infinite. These pathwise facts
require no measurability or stopping-time hypothesis and let local-martingale, stochastic-integral,
and optional-ray arguments retain the continuity, right continuity, or càdlàg regularity of stopped
stages. On a time order with successors, the increment of the stopped process `u^τ` from `i` to
`Order.succ i` is the increment of `u` on the event `{i < τ}`
(`MeasureTheory.stoppedProcess_succ_sub_stoppedProcess`), and the increment of the started process
`u - u^τ` is the increment of `u` on `{τ ≤ i}`
(`MeasureTheory.sub_stoppedProcess_succ_sub_sub_stoppedProcess`).

Simultaneous almost-surely diverging random times eventually leave every deterministic time
below the stopping horizon (`MeasureTheory.ae_eventuallyEq_stoppedProcess`). Simultaneous
almost-sure nonnegativity controls random-time evaluations, including stopped processes
restricted by an indicator (`MeasureTheory.ae_nonneg_stoppedProcess_indicator`). Pathwise set
membership up to the random time also passes to the stopped process, and, under a finite
measure, almost-sure agreements with almost-everywhere strongly measurable stage variables along
random times diverging to `⊤` converge in measure to the unstopped slice
(`MeasureTheory.tendstoInMeasure_of_stoppedProcess_ae_eq`). Under a finite measure, stopping a
sequence that converges in measure at a null measurable random time `τ` with values in
`WithTop ℕ` gives a sequence converging in measure to the limit where `τ = ⊤` and to the stopped
value elsewhere (`MeasureTheory.TendstoInMeasure.stoppedProcess`). Stopping also preserves
indistinguishability (`ProbabilityTheory.Indistinguishable.stoppedProcess`). Under a finite
measure, truncating an almost-everywhere measurable `WithTop ℝ≥0`-valued time at a deterministic
bound `T : ℝ≥0` yields an integrable finite approximation
(`MeasureTheory.integrable_untopA_const_min`). For a real sequence adapted to a discrete filtration,
the event that its partial sums up to time `j` are at most a `𝒢 j`-measurable threshold lies in
`𝒢 j` (`TauCeti.MeasureTheory.measurableSet_sum_range_le`), so stopping before these partial sums
first exceed the threshold is predictable.

Rounding a stopping time up to a finite set of times gives a stopping time
(`MeasureTheory.IsStoppingTime.ceil`). On a second-countable linear order, the supremum over the
times `t < τ` of a process with (almost surely) right-continuous paths and measurable values is
(almost everywhere) measurable (`TauCeti.measurable_iSup_lt`, `TauCeti.aemeasurable_iSup_lt`),
since it is a supremum over the countable set of times of `TauCeti.denseSet ι` before `τ`
(`TauCeti.measurable_iSup_denseSet_lt`).

## Provenance

`MeasureTheory.IsStoppingTime.ceil`, `TauCeti.measurable_iSup_denseSet_lt`,
`TauCeti.measurable_iSup_lt` and `TauCeti.aemeasurable_iSup_lt` are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/DenseCountable.lean` by Rémy Degenne.
-/

public section

namespace MeasureTheory

/-- The identically infinite time is a stopping time for any filtration. -/
theorem isStoppingTime_top {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ι mΩ) : IsStoppingTime ℱ (fun _ ↦ (⊤ : WithTop ι)) :=
  fun _ ↦ by simp

namespace IsStoppingTime

/-- A stopping time for a filtration is also a stopping time for any larger filtration. -/
theorem mono_filtration {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {ℱ 𝒢 : Filtration ι mΩ} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime ℱ τ) (h : ℱ ≤ 𝒢) : IsStoppingTime 𝒢 τ :=
  fun t => h t _ (hτ.measurableSet_le t)

/-- The stopping σ-algebra of the identically infinite stopping time is `⨆ t, ℱ t`. -/
@[simp]
theorem measurableSpace_top {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ι mΩ) :
    (isStoppingTime_top ℱ).measurableSpace = ⨆ t, ℱ t := by
  ext s
  simp [IsStoppingTime.measurableSet]

/-- Gluing two stopping times along an event measurable in both stopping σ-algebras yields a
stopping time, with no ordering assumption between the two times. -/
theorem piecewise {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ η : Ω → WithTop ι} {s : Set Ω} [DecidablePred (· ∈ s)]
    (hτ : IsStoppingTime ℱ τ) (hη : IsStoppingTime ℱ η)
    (hsτ : MeasurableSet[hτ.measurableSpace] s)
    (hsη : MeasurableSet[hη.measurableSpace] s) :
    IsStoppingTime ℱ (s.piecewise τ η) := by
  intro t
  have heq : {ω | s.piecewise τ η ω ≤ t} = s ∩ {ω | τ ω ≤ t} ∪ sᶜ ∩ {ω | η ω ≤ t} := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [Set.piecewise, hω]
  rw [heq]
  exact (((hτ.measurableSet s).mp hsτ).2 t).union (((hη.measurableSet sᶜ).mp hsη.compl).2 t)

/-- Restricting a stopping time `τ` to an event known at `τ` (setting it to `⊤` on the complement)
produces a stopping time; this is the restriction `τ_A` of `τ` to `A` (Dellacherie–Meyer,
Chapter IV). -/
theorem piecewise_top {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} {s : Set Ω} [DecidablePred (· ∈ s)]
    (hτ : IsStoppingTime ℱ τ) (hs : MeasurableSet[hτ.measurableSpace] s) :
    IsStoppingTime ℱ (s.piecewise τ (fun _ ↦ ⊤)) :=
  hτ.piecewise (isStoppingTime_top ℱ) hs
    (hτ.measurableSpace_mono (isStoppingTime_top ℱ) (fun _ ↦ le_top) s hs)

/-- For a stopping time with values in `WithTop ℕ`, the event `{τ = t}` is known at time `t`,
with `t` cast to `WithTop ℕ` as a natural number. -/
theorem measurableSet_eq_natCast {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | τ ω = t} := by
  simpa only [Nat.cast_withTop] using hτ.measurableSet_eq t

/-- For a stopping time with values in `WithTop ℕ`, the event `{τ ≤ t}` is known at time `t`,
with `t` cast to `WithTop ℕ` as a natural number. -/
theorem measurableSet_le_natCast {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | τ ω ≤ t} := by
  simpa only [Nat.cast_withTop] using hτ.measurableSet_le t

/-- Under a probability measure, the probability that a stopping time with values in `WithTop ℕ`
has not occurred by time `t` is one minus the probability that it has. -/
theorem measureReal_setOf_lt_eq_one_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hτ : IsStoppingTime ℱ τ) (t : ℕ) :
    μ.real {ω | ↑t < τ ω} = 1 - μ.real {ω | τ ω ≤ t} := by
  rw [← probReal_compl_eq_one_sub (ℱ.le t _ (hτ.measurableSet_le_natCast t))]
  congr 1
  ext ω
  simp [not_le]

/-- If the σ-algebra of a filtration at time `i` is trivial, a stopping time is either at most `i`
at every outcome or at no outcome. -/
theorem forall_le_or_forall_not_le_of_eq_bot {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {i : ι}
    (hi : ℱ i = ⊥) : (∀ ω, τ ω ≤ i) ∨ ∀ ω, ¬τ ω ≤ i := by
  have h := hτ i
  rw [hi, MeasurableSpace.measurableSet_bot_iff] at h
  rcases h with h | h
  · exact Or.inr (Set.eq_empty_iff_forall_notMem.1 h)
  · exact Or.inl (Set.eq_univ_iff_forall.1 h)

/-- The ceiling of a stopping time in a finite set is a stopping time. -/
lemma ceil {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (D : Finset ι) :
    IsStoppingTime 𝓕 (D.ceil ∘ τ) := by
  intro t
  have h_eq : {ω | (D.ceil ∘ τ) ω ≤ t} = ⋃ u ∈ {u ∈ D | u ≤ t}, {ω | τ ω ≤ u} := by
    ext ω
    simp [Finset.ceil_le_coe_iff, and_assoc]
  rw [h_eq]
  exact Finset.measurableSet_biUnion _ fun u hu ↦ 𝓕.mono (Finset.mem_filter.1 hu).2 _ (hτ u)

end IsStoppingTime

end MeasureTheory

/-- The finite supremum of stopping times is a stopping time.
The empty supremum is the constant bottom time. -/
theorem Finset.isStoppingTime_sup {κ ι Ω : Type*}
    [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {ℱ : MeasureTheory.Filtration ι mΩ}
    (s : Finset κ) {τ : κ → Ω → WithTop ι}
    (hτ : ∀ j ∈ s, MeasureTheory.IsStoppingTime ℱ (τ j)) :
    MeasureTheory.IsStoppingTime ℱ (fun ω ↦ s.sup (fun j ↦ τ j ω)) := by
  have h := Finset.sup_induction
    (p := fun σ : Ω → WithTop ι ↦ MeasureTheory.IsStoppingTime ℱ σ)
    (MeasureTheory.isStoppingTime_const ℱ ⊥) (fun _ ha _ hb ↦ ha.max hb) hτ
  have heq : s.sup τ = fun ω ↦ s.sup (fun j ↦ τ j ω) := funext (s.sup_apply τ)
  exact heq ▸ h

open Filter Set
open scoped Topology

/-- Stopping preserves continuity of a path, without any measurability or stopping-time
assumption on the random time. At an infinite stopping time the path is unchanged. -/
theorem Continuous.stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [TopologicalSpace E]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω}
    (hX : Continuous (X · ω)) :
    Continuous (MeasureTheory.stoppedProcess X τ · ω) := by
  cases hτ : τ ω with
  | top => simpa [MeasureTheory.stoppedProcess, hτ] using hX
  | coe u =>
    simpa only [MeasureTheory.stoppedProcess, hτ, ← WithTop.coe_min,
      WithTop.untopA, WithTop.untopD_coe, Function.comp_def, id_eq] using
      hX.comp (continuous_id.min continuous_const)

/-- Stopping preserves right continuity of a path at a given time, without any measurability
assumption on the random time. At an infinite stopping time the path is unchanged. -/
theorem ContinuousWithinAt.stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}
    (hX : ContinuousWithinAt (X · ω) (Ioi t) t) :
    ContinuousWithinAt (MeasureTheory.stoppedProcess X τ · ω) (Ioi t) t := by
  cases hτ : τ ω with
  | top => simpa [MeasureTheory.stoppedProcess, hτ] using hX
  | coe u =>
    by_cases htu : t < u
    · refine hX.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds htu)] with s hs
        exact MeasureTheory.stoppedProcess_eq_of_le (by simpa [hτ] using hs.le)
      · exact MeasureTheory.stoppedProcess_eq_of_le (by simpa [hτ] using htu.le)
    · have hut : u ≤ t := le_of_not_gt htu
      refine (continuousWithinAt_const (b := X (τ ω).untopA ω)).congr
        (fun s hs => ?_) ?_
      · exact MeasureTheory.stoppedProcess_eq_of_ge (by simpa [hτ] using hut.trans hs.le)
      · exact MeasureTheory.stoppedProcess_eq_of_ge (by simpa [hτ] using hut)

/-- Stopping preserves the càdlàg property of a path globally, without any measurability or
stopping-time assumption on the random time. At an infinite time the path is unchanged, and at a
finite time `u` it freezes at `X u ω` on `[u, ∞)` while retaining the existence of left limits
everywhere. -/
theorem IsCadlag.stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [TopologicalSpace E]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω}
    (hX : IsCadlag (X · ω)) :
    IsCadlag (MeasureTheory.stoppedProcess X τ · ω) := by
  cases hτ : τ ω with
  | top => simpa [MeasureTheory.stoppedProcess, hτ] using hX
  | coe u =>
    have heq : (MeasureTheory.stoppedProcess X τ · ω) = fun t ↦ X (min t u) ω := by
      ext t
      simp only [MeasureTheory.stoppedProcess, hτ]
      rw [← WithTop.coe_min]
      simp only [WithTop.untopA, WithTop.untopD_coe]
    exact heq ▸ hX.comp_min_const u

namespace MeasureTheory

/-- A path that stays in a set up to a random time also stays in that set when stopped.
No measurability or stopping-time assumption is needed. -/
theorem stoppedProcess_mem {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {s : Set E}
    (hX : ∀ u : ι, (u : WithTop ι) ≤ τ ω → X u ω ∈ s) (t : ι) :
    stoppedProcess X τ t ω ∈ s := by
  by_cases ht : (t : WithTop ι) ≤ τ ω
  · rw [stoppedProcess_eq_of_le ht]
    exact hX t ht
  · rw [stoppedProcess_eq_of_ge (le_of_not_ge ht)]
    exact hX _ (by cases τ ω <;> simp)

/-- Evaluate the stopped process restricted to the event that its random time is positive.
No measurability or stopping-time assumption is needed. -/
theorem stoppedProcess_indicator_pos_apply {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [Zero E] {X : ι → Ω → E} (τ : Ω → WithTop ι) (t : ι) (ω : Ω) :
    stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (X t)) τ t ω =
      if ⊥ < τ ω then X (min (t : WithTop ι) (τ ω)).untopA ω else 0 := by
  rw [stoppedProcess_indicator_comm]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, stoppedProcess]

/-- Stopping the `{⊥ < τ}`-indicator restriction of a process agrees with stopping the process
itself when `τ` is everywhere strictly positive. -/
theorem stoppedProcess_indicator_pos {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [Zero E] (X : ι → Ω → E) {τ : Ω → WithTop ι} (hτ : ∀ ω, (⊥ : WithTop ι) < τ ω) :
    stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ =
      stoppedProcess X τ := by
  ext t ω
  simp only [stoppedProcess_indicator_comm']
  exact Set.indicator_of_mem (hτ ω) _

/-- Pointwise evaluation of a stopped process. -/
theorem stoppedProcess_apply {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    (u : ι → Ω → E) (τ : Ω → WithTop ι) (i : ι) (ω : Ω) :
    stoppedProcess u τ i ω = u (min (i : WithTop ι) (τ ω)).untopA ω := rfl

/-- Two processes that agree on a path up to the random time `τ ω` have equal stopped values
on that path. -/
theorem stoppedProcess_congr {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {t : ι} {ω : Ω}
    (h : ∀ u : ι, (u : WithTop ι) ≤ τ ω → X u ω = Y u ω) :
    stoppedProcess X τ t ω = stoppedProcess Y τ t ω := by
  by_cases ht : (t : WithTop ι) ≤ τ ω
  · rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht, h t ht]
  · rw [stoppedProcess_eq_of_ge (le_of_not_ge ht), stoppedProcess_eq_of_ge (le_of_not_ge ht),
      h _ (by cases τ ω <;> simp)]

/-- At the initial time, stopping leaves any process unchanged. -/
@[simp]
theorem stoppedProcess_bot {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    (u : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess u τ ⊥ = u ⊥ := by
  ext ω
  exact stoppedProcess_eq_of_le (by simp)

/-- When time starts at zero, stopping preserves the value at zero. -/
@[simp]
theorem stoppedProcess_zero {ι Ω E : Type*} [LinearOrder ι] [Zero ι] [IsBotZeroClass ι]
    (u : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess u τ 0 = u 0 := by
  let := IsBotZeroClass.toOrderBot ι
  exact stoppedProcess_bot u τ

/-- The increment of a stopped process from `i` to `Order.succ i` is the increment of the process
on the event `{i < τ}` that the process has not stopped by time `i`, and zero elsewhere. -/
theorem stoppedProcess_succ_sub_stoppedProcess {ι Ω β : Type*} [LinearOrder ι] [SuccOrder ι]
    [Nonempty ι] [AddGroup β] (u : ι → Ω → β) (τ : Ω → WithTop ι) (i : ι) :
    stoppedProcess u τ (Order.succ i) - stoppedProcess u τ i =
      {ω | (i : WithTop ι) < τ ω}.indicator (u (Order.succ i) - u i) := by
  ext ω
  cases hτ : τ ω with
  | top => simp [stoppedProcess, hτ]
  | coe k =>
    rcases lt_or_ge i k with hik | hki
    · simp [stoppedProcess, hτ, hik, hik.le, Order.succ_le_of_lt hik]
    · simp [stoppedProcess, hτ, hki.not_gt, hki, hki.trans (Order.le_succ i)]

/-- The decrease of a stopped process from `i` to `Order.succ i` is the decrease of the process
on the event `{i < τ}` and zero elsewhere. -/
theorem stoppedProcess_sub_stoppedProcess_succ {ι Ω β : Type*} [LinearOrder ι] [SuccOrder ι]
    [Nonempty ι] [AddGroup β] (u : ι → Ω → β) (τ : Ω → WithTop ι) (i : ι) :
    stoppedProcess u τ i - stoppedProcess u τ (Order.succ i) =
      {ω | (i : WithTop ι) < τ ω}.indicator (u i - u (Order.succ i)) := by
  rw [← neg_sub, stoppedProcess_succ_sub_stoppedProcess u τ i, ← Set.indicator_neg', neg_sub]

/-- The increment of a started process `u - u^τ` from `i` to `Order.succ i` is the increment of the
process on the event `{τ ≤ i}` that the process has stopped by time `i`, and zero elsewhere. -/
theorem sub_stoppedProcess_succ_sub_sub_stoppedProcess {ι Ω β : Type*} [LinearOrder ι]
    [SuccOrder ι] [Nonempty ι] [AddCommGroup β] (u : ι → Ω → β) (τ : Ω → WithTop ι) (i : ι) :
    (u (Order.succ i) - stoppedProcess u τ (Order.succ i)) - (u i - stoppedProcess u τ i) =
      {ω | τ ω ≤ (i : WithTop ι)}.indicator (u (Order.succ i) - u i) := by
  have hc : {ω | τ ω ≤ (i : WithTop ι)} = {ω | (i : WithTop ι) < τ ω}ᶜ := by
    ext ω
    simp
  rw [hc, Set.indicator_compl, ← stoppedProcess_succ_sub_stoppedProcess]
  abel

variable {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] [Zero E] [Preorder E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {s : Set Ω}

/-- A simultaneously almost-surely nonnegative process, stopped and restricted by an indicator,
is almost surely nonnegative at each fixed time. The random time need not be a stopping time. -/
theorem ae_nonneg_stoppedProcess_indicator
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω) (τ : Ω → WithTop ι) (t : ι) :
    0 ≤ᵐ[P] stoppedProcess (fun u ↦ s.indicator (X u)) τ t := by
  filter_upwards [hpos] with ω hω
  by_cases ht : (t : WithTop ι) ≤ τ ω
  · rw [stoppedProcess_eq_of_le ht]
    exact Set.indicator_apply_nonneg (fun _ ↦ hω t)
  · rw [stoppedProcess_eq_of_ge (le_of_not_ge ht)]
    exact Set.indicator_apply_nonneg (fun _ ↦ hω _)

/-- If random times `τ` diverge almost surely to `⊤` along a filter `l`, then at any fixed time
`t` the stopped process `stoppedProcess X (τ k) t` eventually agrees with `X t` almost surely. -/
theorem ae_eventuallyEq_stoppedProcess {ι α Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter α} (X : ι → Ω → E) {τ : α → Ω → WithTop ι} (t : ι)
    (hτ_top : ∀ᵐ ω ∂P, Tendsto (τ · ω) l (𝓝 ⊤)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in l, stoppedProcess X (τ k) t ω = X t ω :=
  hτ_top.mono fun _ hω ↦ ((WithTop.tendsto_nhds_top_iff _).mp hω t).mono fun _ hk ↦
    stoppedProcess_eq_of_le hk.le

/-- If random times `τ k` diverge almost surely to `⊤` and each stopped slice
`stoppedProcess X (τ k) t` agrees almost everywhere with an `AEStronglyMeasurable` variable `U k`,
then `U k` converges to `X t` in `P`-measure on a finite measure space. No measurability or
stopping-time assumption on `X` or `τ k` is needed. -/
theorem tendstoInMeasure_of_stoppedProcess_ae_eq {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [PseudoEMetricSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → Ω → E} {τ : ℕ → Ω → WithTop ι} {U : ℕ → Ω → E} {t : ι}
    (hτ_top : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hUm : ∀ k, AEStronglyMeasurable (U k) P)
    (hX_stop : ∀ k, stoppedProcess X (τ k) t =ᵐ[P] U k) :
    TendstoInMeasure P U atTop (X t) :=
  (tendstoInMeasure_of_tendsto_ae (fun k ↦ (hUm k).congr (hX_stop k).symm)
    ((ae_eventuallyEq_stoppedProcess X t hτ_top).mono fun _ hω ↦
      tendsto_const_nhds.congr' (hω.mono fun _ hk ↦ hk.symm))).congr_left hX_stop

/-- **Stopping preserves convergence in measure.** On a finite measure space, let `u n` converge in
measure to `v` and let `τ` be a null measurable random time valued in `WithTop ℕ`. Then the
stopped process `u (min n τ)` converges in measure to the function equal to `v` where `τ = ⊤` and
to the stopped value `u τ` where `τ` is finite. -/
theorem TendstoInMeasure.stoppedProcess {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [PseudoEMetricSpace E] {τ : Ω → WithTop ℕ} {u : ℕ → Ω → E} {v : Ω → E}
    (h : TendstoInMeasure μ u atTop v) (hτ : NullMeasurable τ μ) :
    TendstoInMeasure μ (stoppedProcess u τ) atTop
      ({ω | τ ω = ⊤}.piecewise v (stoppedValue u τ)) := by
  intro ε hε
  -- Where `τ` is finite, the stopped process equals the stopped value from time `τ` on, so it can
  -- differ from the limit only where `u n` is far from `v`, or where `n < τ < ⊤`.
  set S : ℕ → Set Ω := fun n ↦ {ω | (n : WithTop ℕ) < τ ω ∧ τ ω ≠ ⊤}
  have hS : Tendsto (fun n ↦ μ (S n)) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : NullMeasurableSet (S n) μ := by
      have : S n = {ω | τ ω ≤ n}ᶜ ∩ {ω | τ ω = ⊤}ᶜ := by ext; simp [S, not_le]
      rw [this]
      exact (hτ measurableSet_Iic).compl.inter (hτ (measurableSet_singleton _)).compl
    have hanti : Antitone S := fun i j hij ω hω ↦
      ⟨lt_of_le_of_lt (WithTop.coe_le_coe.2 hij) hω.1, hω.2⟩
    have hempty : ⋂ n, S n = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 (Set.mem_iInter.1 hω 0).2
      exact (Set.mem_iInter.1 hω j).1.ne hj
    simpa only [hempty, measure_empty, Function.comp_def] using tendsto_measure_iInter_atTop
      hmeas hanti ⟨0, measure_ne_top μ _⟩
  -- Off `S n`, the stopped process agrees with `u n` where `τ = ⊤` and with the limit elsewhere.
  refine tendsto_measure_ge_of_eventually_le (rate := fun _ ↦ ε) (δ := fun _ ↦ ε)
    (.of_forall fun _ ↦ le_rfl) hS (h ε hε) (.of_forall fun n ω hω ↦ ?_)
  rcases hτω : τ ω with _ | j
  · rw [stoppedProcess_eq_of_le (hτω ▸ le_top), Set.piecewise_eq_of_mem _ _ _ hτω]
  · have hjn : j ≤ n := not_lt.1 fun hnj ↦
      hω ⟨hτω ▸ WithTop.coe_lt_coe.2 hnj, hτω ▸ WithTop.coe_ne_top⟩
    rw [stoppedProcess_eq_of_ge (hτω ▸ WithTop.coe_le_coe.2 hjn),
      Set.piecewise_eq_of_notMem _ _ _ (by simp [hτω]), stoppedValue, edist_self]
    exact zero_le

open scoped NNReal

/-- For any almost everywhere measurable `WithTop ℝ≥0`-valued function and deterministic horizon
`T`, the truncated value `(min T (τ ω)).untopA` is integrable under any finite measure. -/
theorem integrable_untopA_const_min {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → WithTop ℝ≥0} (hτ : AEMeasurable τ P) (T : ℝ≥0) :
    Integrable (fun ω ↦ ((min (T : WithTop ℝ≥0) (τ ω)).untopA : ℝ)) P :=
  Integrable.of_bound
    ((measurable_coe_nnreal_real.comp
      (measurable_const.min hτ.measurable_mk).untopA).aestronglyMeasurable.congr
      (hτ.ae_eq_mk.symm.fun_comp fun x : WithTop ℝ≥0 ↦ ((min (T : WithTop ℝ≥0) x).untopA : ℝ))) T
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_le_coe]
      exact WithTop.untopA_le (min_le_left _ _))

end MeasureTheory

namespace TauCeti.MeasureTheory

open _root_.MeasureTheory Finset

/-- For a real sequence `p` strongly adapted to a filtration `𝒢` indexed by `ℕ` and a
`𝒢 j`-measurable `δ`, the event `{∑_{i ≤ j} p i ≤ δ}` lies in `𝒢 j`. For a threshold `δ` known at
time `0`, the decision to keep the term `p j` in the sum stopped before its partial sums first
exceed `δ` is thus known at time `j`. -/
theorem measurableSet_sum_range_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {𝒢 : Filtration ℕ m₀}
    {p : ℕ → Ω → ℝ} (hp : StronglyAdapted 𝒢 p) {δ : Ω → ℝ} {j : ℕ}
    (hδ : StronglyMeasurable[𝒢 j] δ) :
    MeasurableSet[𝒢 j] {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω} :=
  measurableSet_le (Finset.measurable_fun_sum _ fun i hi ↦ (hp i).measurable.mono
      (𝒢.mono (Nat.lt_succ_iff.1 (mem_range.1 hi))) le_rfl) hδ.measurable

end TauCeti.MeasureTheory

namespace ProbabilityTheory.Indistinguishable

open MeasureTheory

/-- Stopping preserves indistinguishability of processes at any random time. -/
theorem stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}
    (hXY : X ≡ᵐ[P] Y) (τ : Ω → WithTop ι) :
    MeasureTheory.stoppedProcess X τ ≡ᵐ[P] MeasureTheory.stoppedProcess Y τ := by
  filter_upwards [hXY] with ω hω t
  simp only [MeasureTheory.stoppedProcess_apply, hω]

end ProbabilityTheory.Indistinguishable

/-! ### Suprema over the times before a stopping time -/

namespace TauCeti

open Filter _root_.MeasureTheory
open scoped ENNReal

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- The supremum over the times `t < τ` in the countable set `denseSet ι` of a process with
measurable values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_denseSet_lt {f : ι → Ω → ℝ≥0∞} (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : t ∈ denseSet ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  refine Measurable.biSup _ (denseSet_countable ι) fun t _ ↦ ?_
  have h_eq : (fun ω ↦ ⨆ (_ : (t : WithTop ι) < τ ω), f t ω) =
      {ω | (t : WithTop ι) < τ ω}.indicator (f t) := by
    ext ω
    by_cases h : (t : WithTop ι) < τ ω <;> simp [h]
  rw [h_eq]
  exact (hf t).indicator (𝓕.le t _ (hτ.measurableSet_gt t))

/-- The supremum over the times `t < τ` of a process with right-continuous paths and measurable
values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_lt {f : ι → Ω → ℝ≥0∞} (hf_rc : ∀ ω, IsRightContinuous (f · ω))
    (hf : ∀ t, Measurable (f t)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  simp_rw [(hf_rc _).iSup_coe_lt_eq_iSup_denseSet]
  exact measurable_iSup_denseSet_lt hf hτ

/-- The supremum over the times `t < τ` of a process with almost surely right-continuous paths and
measurable values is almost everywhere measurable, for a stopping time `τ`. -/
lemma aemeasurable_iSup_lt {P : Measure Ω} {f : ι → Ω → ℝ≥0∞}
    (hf_rc : ∀ᵐ ω ∂P, IsRightContinuous (f · ω)) (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω) P :=
  (measurable_iSup_denseSet_lt hf hτ).aemeasurable.congr <| by
    filter_upwards [hf_rc] with ω hω
    exact (hω.iSup_coe_lt_eq_iSup_denseSet _).symm

end TauCeti
