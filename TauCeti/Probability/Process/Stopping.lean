/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Process.Indistinguishable
import TauCeti.Order.WithBot
public import TauCeti.Topology.Order.Cadlag

/-!
# Stopping times and stopped paths

A stopping time remains a stopping time for a larger filtration. This transports stopping
arguments and localizing sequences when augmenting a filtration. Finite suprema preserve
the stopping-time property, as does gluing two stopping times along an event measurable in both
stopping σ-algebras (`MeasureTheory.IsStoppingTime.piecewise`); in particular, restricting a
stopping time to an event known at that time by setting it to `⊤` outside (`piecewise_top`) yields
a stopping time.

Stopping preserves path continuity, right continuity at each time, and the càdlàg property globally
(`IsCadlag.stoppedProcess`), including when the stopping time is infinite. These pathwise facts
require no measurability or stopping-time hypothesis and let local-martingale, stochastic-integral,
and optional-ray arguments retain the continuity, right continuity, or càdlàg regularity of stopped
stages. When random times tend to `⊤`, the stopped values at a fixed time eventually agree with
the original process (`MeasureTheory.eventually_stoppedProcess_eq_of_tendsto` and
`MeasureTheory.eventually_stoppedProcess_indicator_pos_eq_of_tendsto`).

Simultaneous almost-surely diverging random times eventually leave every deterministic time
below the stopping horizon (`MeasureTheory.ae_eventuallyEq_stoppedProcess`). Simultaneous
almost-sure nonnegativity controls random-time evaluations, including stopped processes
restricted by an indicator (`MeasureTheory.ae_nonneg_stoppedProcess_indicator`). Pathwise set
membership up to the random time also passes to the stopped process, and, under a finite
measure, almost-sure agreements with almost-everywhere strongly measurable stage variables along
random times diverging to `⊤` converge in measure to the unstopped slice
(`MeasureTheory.tendstoInMeasure_of_stoppedProcess_ae_eq`). Stopping also preserves
indistinguishability (`ProbabilityTheory.Indistinguishable.stoppedProcess`). Restricting a
strongly progressive process to `{⊥ < τ}` before stopping preserves strong progressivity
(`MeasureTheory.IsStronglyProgressive.stoppedProcess_indicator_pos`), algebraic operations
commute with `{⊥ < τ}`-stopped processes (`MeasureTheory.stoppedProcess_indicator_pos_smul`,
`_add`, `_sub`, `_mul`, `_pow`, `_sq_sub`), deterministic processes vanishing at `⊥` evaluate via
truncation (`MeasureTheory.stoppedProcess_indicator_pos_of_map_bot`,
`MeasureTheory.stoppedProcess_indicator_linear`), and under a finite measure, truncating
almost-everywhere measurable `WithTop ℝ≥0`-valued times at a deterministic bound `T : ℝ≥0` yields
integrable finite approximations (`MeasureTheory.integrable_untopA_const_min`) whose expectations
converge to `T * P.real univ` when the times diverge almost surely to `⊤`
(`MeasureTheory.tendsto_integral_untopA_const_min`). For a real sequence adapted to a discrete
filtration, the event that its partial sums up to time `j` are at most a `𝒢 j`-measurable
threshold lies in `𝒢 j` (`TauCeti.MeasureTheory.measurableSet_sum_range_le`), so stopping before
these partial sums first exceed the threshold is predictable.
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

open Filter Set TopologicalSpace
open scoped Topology

/-- Stopping a process restricted to an event yields the stopped path on that event and the zero
path outside it. -/
theorem MeasureTheory.stoppedProcess_indicator_path {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [Zero E] (X : ι → Ω → E) (s : Set Ω) (τ : Ω → WithTop ι) (ω : Ω) [Decidable (ω ∈ s)] :
    (fun t ↦ MeasureTheory.stoppedProcess (fun u ↦ s.indicator (X u)) τ t ω) =
      if ω ∈ s then (fun t ↦ MeasureTheory.stoppedProcess X τ t ω) else 0 := by
  ext t; by_cases h : ω ∈ s <;> simp [MeasureTheory.stoppedProcess_indicator_comm, h]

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

/-- Stopping a process restricted to an event preserves continuity of a path. -/
theorem Continuous.stoppedProcess_indicator {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} {s : Set Ω} {τ : Ω → WithTop ι} {ω : Ω} (hX : Continuous (X · ω)) :
    Continuous (MeasureTheory.stoppedProcess (fun t ↦ s.indicator (X t)) τ · ω) := by
  classical rw [MeasureTheory.stoppedProcess_indicator_path]
  split_ifs <;> [exact hX.stoppedProcess; exact continuous_const]

/-- Stopping a process restricted to an event preserves right continuity of a path at each
time. -/
theorem ContinuousWithinAt.stoppedProcess_indicator {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} {s : Set Ω} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}
    (hX : ContinuousWithinAt (X · ω) (Ioi t) t) :
    ContinuousWithinAt
      (MeasureTheory.stoppedProcess (fun u ↦ s.indicator (X u)) τ · ω) (Ioi t) t := by
  classical rw [MeasureTheory.stoppedProcess_indicator_path]
  split_ifs <;> [exact hX.stoppedProcess; exact continuousWithinAt_const]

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
  · rw [stoppedProcess_eq_of_le ht]; exact hX t ht
  · rw [stoppedProcess_eq_of_ge (le_of_not_ge ht)]; exact hX _ (by cases τ ω <;> simp)

/-- Evaluate the stopped process restricted to the event that its random time is positive.
No measurability or stopping-time assumption is needed. -/
theorem stoppedProcess_indicator_pos_apply {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [Zero E] {X : ι → Ω → E} (τ : Ω → WithTop ι) (t : ι) (ω : Ω) :
    stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (X t)) τ t ω =
      if ⊥ < τ ω then X (min (t : WithTop ι) (τ ω)).untopA ω else 0 := by
  simp [stoppedProcess, Set.indicator_apply]

/-- Scalar multiplication commutes with stopping on `{⊥ < τ}`. -/
@[simp]
theorem stoppedProcess_indicator_pos_smul {R ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [Zero E] [SMulZeroClass R E] (a : R) (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (fun ω ↦ a • X t ω)) τ =
      fun t ω ↦ a • stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ t ω := by
  ext t ω; simp only [stoppedProcess_indicator_pos_apply]; split_ifs <;> simp

/-- Pointwise addition commutes with stopping on `{⊥ < τ}`. -/
@[simp]
theorem stoppedProcess_indicator_pos_add {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [AddMonoid E] (X Y : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (fun ω ↦ X t ω + Y t ω)) τ =
      fun t ω ↦ stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ t ω +
        stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (Y t)) τ t ω := by
  ext t ω; simp only [stoppedProcess_indicator_pos_apply]; split_ifs <;> simp

/-- Pointwise subtraction commutes with stopping on `{⊥ < τ}`. -/
@[simp]
theorem stoppedProcess_indicator_pos_sub {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [AddGroup E] (X Y : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (fun ω ↦ X t ω - Y t ω)) τ =
      fun t ω ↦ stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ t ω -
        stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (Y t)) τ t ω := by
  ext t ω; simp only [stoppedProcess_indicator_pos_apply]; split_ifs <;> simp

/-- Pointwise multiplication commutes with stopping on `{⊥ < τ}`. -/
@[simp]
theorem stoppedProcess_indicator_pos_mul {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [MulZeroClass E] (X Y : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (fun ω ↦ X t ω * Y t ω)) τ =
      fun t ω ↦ stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ t ω *
        stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (Y t)) τ t ω := by
  ext t ω; simp only [stoppedProcess_indicator_pos_apply]; split_ifs <;> simp

/-- Positive integer powers commute with stopping on `{⊥ < τ}`. -/
@[simp]
theorem stoppedProcess_indicator_pos_pow {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [MonoidWithZero E] (X : ι → Ω → E) {n : ℕ} (hn : n ≠ 0) (τ : Ω → WithTop ι) :
    stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (fun ω ↦ X t ω ^ n)) τ =
      fun t ω ↦ stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ t ω ^ n := by
  ext t ω; simp only [stoppedProcess_indicator_pos_apply]; split_ifs <;> simp [zero_pow hn]

/-- Squaring minus another process commutes with stopping on `{⊥ < τ}`. -/
theorem stoppedProcess_indicator_pos_sq_sub {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [Ring E] (X A : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (fun ω ↦ X t ω ^ 2 - A t ω)) τ =
      fun t ω ↦ stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ t ω ^ 2 -
        stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (A t)) τ t ω := by simp

/-- Evaluating the stopped restriction to `{⊥ < τ}` of a deterministic process `u ↦ f u` with
`f ⊥ = 0` simplifies to `f (min (t : WithTop ι) (τ ω)).untopA`. -/
theorem stoppedProcess_indicator_pos_of_map_bot {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [Zero E] {f : ι → E} (hf : f ⊥ = 0) (τ : Ω → WithTop ι) (t : ι) (ω : Ω) :
    stoppedProcess (fun u ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (fun _ ↦ f u)) τ t ω =
      f (min (t : WithTop ι) (τ ω)).untopA := by
  rw [stoppedProcess_indicator_pos_apply]; split_ifs with h; { rfl }
  rw [not_lt, le_bot_iff] at h; rw [h, min_eq_right bot_le, WithTop.untopA_bot, hf]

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
    stoppedProcess u τ ⊥ = u ⊥ := by ext ω; exact stoppedProcess_eq_of_le (by simp)

/-- If a family of random times diverges to `⊤` at `ω`, then the stopped process at fixed time `u`
eventually agrees with `X u ω`. -/
theorem eventually_stoppedProcess_eq_of_tendsto {ι κ Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] {l : Filter κ} {X : ι → Ω → E}
    {τ : κ → Ω → WithTop ι} {u : ι} {ω : Ω} (hω : Tendsto (τ · ω) l (𝓝 ⊤)) :
    ∀ᶠ n in l, stoppedProcess X (τ n) u ω = X u ω :=
  (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top u))).mono fun _ hn ↦
    stoppedProcess_eq_of_le hn.le

/-- If a family of random times diverges to `⊤` at `ω`, then the stopped process restricted to
`{⊥ < τ n}` at fixed time `u` eventually agrees with `X u ω`. -/
theorem eventually_stoppedProcess_indicator_pos_eq_of_tendsto {ι κ Ω E : Type*}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [Zero E]
    {l : Filter κ} {X : ι → Ω → E} {τ : κ → Ω → WithTop ι} {u : ι} {ω : Ω}
    (hω : Tendsto (τ · ω) l (𝓝 ⊤)) :
    ∀ᶠ n in l, stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ n ω}.indicator (X t))
      (τ n) u ω = X u ω :=
  (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top u))).mono fun _ hn ↦ by
    rw [stoppedProcess_eq_of_le hn.le, Set.indicator_of_mem (bot_le.trans_lt hn)]

/-- Evaluating an indicator-stopped process at `τ ≤ σ` factors through the stopped process at
`σ` evaluated at `(min t (τ ω)).untopA`. -/
theorem stoppedProcess_indicator_pos_stoppedProcess_of_le {ι Ω E : Type*} [LinearOrder ι]
    [OrderBot ι] [Zero E] (X : ι → Ω → E) {σ τ : Ω → WithTop ι} (hle : τ ≤ σ) (t : ι) (ω : Ω) :
    stoppedProcess (fun u ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X u)) τ t ω =
      if (⊥ : WithTop ι) < τ ω then
        stoppedProcess (fun u ↦ {ω | (⊥ : WithTop ι) < σ ω}.indicator (X u)) σ
          (min (t : WithTop ι) (τ ω)).untopA ω
      else 0 := by
  rw [stoppedProcess_indicator_pos_apply]; split_ifs with hω
  · simp only [stoppedProcess_indicator_pos_apply, lt_of_lt_of_le hω (hle ω), ↓reduceIte]
    congr 2; rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top
      (min_le_left _ _)), WithTop.coe_untop, min_eq_left ((min_le_right _ _).trans (hle ω))]
  · rfl

/-- Restopping an indicator-stopped process at an earlier random time `τ ≤ σ` agrees with
indicator-stopping directly at `τ`. -/
theorem stoppedProcess_indicator_pos_of_le {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [Zero E] (X : ι → Ω → E) {σ τ : Ω → WithTop ι} (hle : τ ≤ σ) :
    stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ =
      stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator
        (stoppedProcess (fun u ↦ {ω | (⊥ : WithTop ι) < σ ω}.indicator (X u)) σ t)) τ := by
  ext t ω; simp [stoppedProcess_indicator_pos_stoppedProcess_of_le X hle t ω,
    stoppedProcess_indicator_pos_apply]

variable {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] [Zero E] [Preorder E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {s : Set Ω}

/-- A simultaneously almost-surely nonnegative process, stopped and restricted by an indicator,
is almost surely nonnegative at each fixed time. The random time need not be a stopping time. -/
theorem ae_nonneg_stoppedProcess_indicator (hpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω)
    (τ : Ω → WithTop ι) (t : ι) :
    0 ≤ᵐ[P] stoppedProcess (fun u ↦ s.indicator (X u)) τ t :=
  hpos.mono fun _ hω ↦ Set.indicator_apply_nonneg fun _ ↦ hω _

/-- Stopping a strongly progressive process restricted to the event that the stopping time is
strictly above the bottom time preserves strong progressivity. -/
theorem IsStronglyProgressive.stoppedProcess_indicator_pos
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [PseudoMetrizableSpace ι] [MeasurableSpace ι] [BorelSpace ι]
    [TopologicalSpace E] [Zero E] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
    {X : ι → Ω → E} (hX : IsStronglyProgressive ℱ X) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime ℱ τ) :
    IsStronglyProgressive ℱ
      (MeasureTheory.stoppedProcess (fun t ↦ {ω | (⊥ : WithTop ι) < τ ω}.indicator (X t)) τ) := by
  intro T; let : MeasurableSpace Ω := ℱ T; convert ((hX.stoppedProcess hτ) T).indicator
    (MeasurableSet.univ.prod (ℱ.mono bot_le _ (hτ.measurableSet_gt ⊥))) using 1
  ext ⟨t, ω⟩; rw [stoppedProcess_indicator_comm]; by_cases hω : (⊥ : WithTop ι) < τ ω <;> simp [hω]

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

open scoped NNReal

/-- Stopping the deterministic linear drift `u _ ↦ c * (u : ℝ)` restricted to `{0 < τ}`
evaluates to `c * ((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ)`. -/
theorem stoppedProcess_indicator_linear {Ω : Type*} (c : ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (ω : Ω) : stoppedProcess (fun u : ℝ≥0 ↦
        {ω | (0 : WithTop ℝ≥0) < τ ω}.indicator (fun _ ↦ c * (u : ℝ))) τ t ω =
      c * ((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ) := by
  simpa only [bot_eq_zero] using stoppedProcess_indicator_pos_of_map_bot (by simp) τ t ω

/-- For any almost everywhere measurable `WithTop ℝ≥0`-valued function and deterministic horizon
`T`, the truncated value `(min T (τ ω)).untopA` is integrable under any finite measure. -/
theorem integrable_untopA_const_min {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → WithTop ℝ≥0} (hτ : AEMeasurable τ P) (T : ℝ≥0) :
    Integrable (fun ω ↦ ((min (T : WithTop ℝ≥0) (τ ω)).untopA : ℝ)) P :=
  Integrable.of_bound ((measurable_subtypeVal.comp
    (measurable_const.min hτ.measurable_mk).untopA).aestronglyMeasurable.congr
      (hτ.ae_eq_mk.symm.fun_comp fun x : WithTop ℝ≥0 ↦ ((min (T : WithTop ℝ≥0) x).untopA : ℝ))) T
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using
      WithTop.untopA_coe_min_le T (τ ω))

/-- For any sequence of almost everywhere measurable `WithTop ℝ≥0`-valued functions diverging
almost surely to `⊤` and any deterministic horizon `T`, the truncated expectations converge to
`T * P.real univ` under any finite measure. -/
theorem tendsto_integral_untopA_const_min {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {τ : ℕ → Ω → WithTop ℝ≥0} (hτm : ∀ n, AEMeasurable (τ n) P)
    (hτ_top : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤)) (T : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, ((min (T : WithTop ℝ≥0) (τ n ω)).untopA : ℝ) ∂P) atTop
      (𝓝 ((T : ℝ) * P.real univ)) := by
  simpa only [integral_const, smul_eq_mul, mul_comm, Measure.real] using
    tendsto_integral_of_dominated_convergence (f := fun _ ↦ (T : ℝ)) (fun _ ↦ (T : ℝ))
      (fun n ↦ (integrable_untopA_const_min (hτm n) T).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all P fun ω ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using
          WithTop.untopA_coe_min_le T (τ n ω))
      (hτ_top.mono fun ω hω ↦ tendsto_const_nhds.congr' <|
        ((WithTop.tendsto_nhds_top_iff _).mp hω T).mono fun _ hn ↦ by
          simp only [min_eq_left hn.le, WithTop.untopA, WithTop.untopD_coe])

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
