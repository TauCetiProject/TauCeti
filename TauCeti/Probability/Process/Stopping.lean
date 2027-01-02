/-
Copyright (c) 2023 Rémy Degenne, 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.Topology.Order.Cadlag
public import TauCeti.Topology.Order.HasNoJumps
public import TauCeti.Topology.Order.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Order.WithBot

/-!
# Stopping times and stopped paths

A stopping time remains a stopping time for a larger filtration, with a larger stopping σ-algebra
(`MeasureTheory.IsStoppingTime.measurableSpace_mono_filtration`). This transports stopping
arguments and localizing sequences when augmenting a filtration. Finite and countable suprema
preserve the stopping-time property (`MeasureTheory.IsStoppingTime.iSup`, for any filtration). The
first time of a finite set at which one of finitely many events, each known at its time, occurs is a
stopping time (`Finset.isStoppingTime_min_filter`). The stopping-time property is also preserved by
rounding up to the least point of a finite set of times
(`MeasureTheory.IsStoppingTime.finset_min_filter_le`) and by gluing two stopping times along an
event measurable in both stopping σ-algebras (`MeasureTheory.IsStoppingTime.piecewise`); in
particular, restricting a stopping time to an event known at that time by setting it to `⊤` outside
(`piecewise_top`) yields a stopping time. For each time `T`, every stopping time can be modified
only where it is at least every time, that is, where it is `⊤` or the greatest time, so that it
occurs by time `T` only where the original one is before a fixed time
(`MeasureTheory.Filtration.exists_forall_exists_isStoppingTime_lt_of_le`), also when `T` is the
greatest time. When the filtration is trivial at a time `i`, a stopping
time is at most `i` either everywhere or nowhere
(`MeasureTheory.IsStoppingTime.forall_le_or_forall_not_le_of_eq_bot`).
When the time index has a countable cofinal family, the event that a stopping time is finite is
known at that time (`MeasureTheory.IsStoppingTime.measurableSet_lt_top`); every event of
`⨆ t, ℱ t` on which it is infinite is known at that time
(`MeasureTheory.IsStoppingTime.measurableSet_of_disjoint_lt_top`). A variable known at a stopping
time `τ` is known at time `t` on the event `{τ ≤ t}`
(`MeasureTheory.IsStoppingTime.stronglyMeasurable_indicator_le`). The event that a stopping time
lies after a time `a` and is followed by a point of a finite set before a time `b` is measurable
(`MeasureTheory.IsStoppingTime.measurableSet_lt_and_exists_le`).
For a right-continuous filtration on a first-countable conditionally complete linear order with a
bottom element, countable infima of stopping times are stopping times
(`MeasureTheory.IsStoppingTime.biInf'`, `MeasureTheory.IsStoppingTime.iInf'`). Unlike Mathlib's
`MeasureTheory.IsStoppingTime.biInf`, this needs no density of the time set and no absence of a
greatest element, so it covers `ℕ` and closed intervals: at a time `i` isolated from the right
the event `{inf τ = i}` is `{inf τ < i}ᶜ ∩ ⋃ n, {τ n ≤ i}`.
For a stopping time with values in `WithTop ℕ`, the events `{τ = t}` and
`{τ ≤ t}` at a natural time `t` are known at time `t`
(`MeasureTheory.IsStoppingTime.measurableSet_le_natCast`), and under a probability measure
`P(τ > t) = 1 - P(τ ≤ t)`.

Stopping at a measurable random time preserves joint strong measurability of a process
(`MeasureTheory.StronglyMeasurable.uncurry_stoppedProcess`).

An integrable random variable known at a stopping time `τ` is unchanged on `{τ ≤ σ}` by conditioning
on the past of a stopping time `σ`
(`MeasureTheory.condExp_stopping_time_ae_eq_restrict_le_of_stronglyMeasurable`). Without a topology
on time, this holds as soon as the events known at `τ` are known at `min τ σ` once restricted to
`{τ ≤ σ}` (`MeasureTheory.condExp_stopping_time_ae_eq_restrict_le_of_measurableSet_inter_le`).
Consequently, for a second-countable order topology on time, conditioning a variable known at `τ` on
the past of `σ` or on the past of `min σ τ` gives the same result
(`MeasureTheory.condExp_min_stopping_time_ae_eq_of_stronglyMeasurable`). This second identity
needs no integrability, since both of its sides vanish for a function which is not integrable. It
gives the tower property at two stopping times: conditioning on the past of `τ` and then on the past
of `σ` is conditioning on the past of `min σ τ`
(`MeasureTheory.condExp_condExp_stopping_time_ae_eq`). This reduces optional sampling of a
martingale at two stopping times `σ`, `τ` to sampling at each of the times `min σ τ` and `τ`.

Stopping preserves path continuity, right continuity at each time or globally
(`IsRightContinuous.stoppedProcess`), monotonicity (`Monotone.stoppedProcess`), the càdlàg
property globally (`IsCadlag.stoppedProcess`), and the absence of jumps
(`TauCeti.HasNoJumps.stoppedProcess`), including when the stopping time is infinite.
A process stopped at a deterministic time `T` has the value of the process at `min t T` at time `t`
(`MeasureTheory.stoppedProcess_const_coe`).
Before a deterministic time `j`, stopping at `min j τ` is stopping at `τ`
(`MeasureTheory.stoppedProcess_min_eq_stoppedProcess`). These pathwise facts require no
measurability or stopping-time hypothesis and let local-martingale, stochastic-integral, and
optional-ray arguments retain the continuity, right continuity, or càdlàg regularity of stopped
stages. On a time order with successors, the increment of the stopped
process `u^τ` from `i` to `Order.succ i` is the increment of `u` on the event `{i < τ}`
(`MeasureTheory.stoppedProcess_succ_sub_stoppedProcess`), and the increment of the started process
`u - u^τ` is the increment of `u` on `{τ ≤ i}`
(`MeasureTheory.sub_stoppedProcess_succ_sub_sub_stoppedProcess`).

A property which holds almost surely on `{τ ≤ t}` for every time `t` holds almost surely on
`{τ < ∞}`, for any random time `τ`, if the time index has a countable cofinal family
(`MeasureTheory.ae_imp_of_forall_ae_le_imp`).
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
(`MeasureTheory.integrable_untopA_const_min`). A time which is almost surely bounded is itself
integrable (`MeasureTheory.integrable_untopA_of_le`), and the means of uniformly bounded times
converge along almost sure convergence (`MeasureTheory.tendsto_integral_untopA_of_le`). For a real
sequence adapted to a discrete filtration, the event that its partial sums up to time `j` are at
most a `𝒢 j`-measurable threshold lies in `𝒢 j`
(`TauCeti.MeasureTheory.measurableSet_sum_range_le`), so stopping before these partial sums first
exceed the threshold is predictable.

## Provenance

The statements of `MeasureTheory.IsStoppingTime.iSup` and
`MeasureTheory.IsStoppingTime.measurableSet_lt_top` follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/Auxiliary/IsStoppingTime.lean` by Rémy Degenne and Kexing Ying. The statements of
`MeasureTheory.stoppedProcess_min_eq_stoppedProcess`, `Monotone.stoppedProcess`,
`Monotone.stoppedProcess_indicator` and `IsRightContinuous.stoppedProcess` follow the same commit,
file `BrownianMotion/Auxiliary/StoppedProcess.lean` by Rémy Degenne and Etienne Marion. No code was
copied from there; the proofs are written from the mathematics.

The proofs of the two conditional-expectation identities are those of Rémy Degenne in Mathlib's
`Mathlib.Probability.Martingale.OptionalSampling`, where the random variable is the value at `τ` of
a martingale indexed by a locally finite order.
-/

public section

open scoped MeasureTheory in
/-- The first point `u` of a finite set `D` of times at which an event `S u`, known at time `u`,
occurs is a stopping time. It is `⊤` where none of these events occurs. -/
theorem Finset.isStoppingTime_min_filter {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ι mΩ} (D : Finset ι) {S : ι → Set Ω}
    [∀ ω, DecidablePred fun u ↦ ω ∈ S u] (hS : ∀ u ∈ D, MeasurableSet[ℱ u] (S u)) :
    MeasureTheory.IsStoppingTime ℱ fun ω ↦ {u ∈ D | ω ∈ S u}.min := by
  intro t
  have heq : {ω | {u ∈ D | ω ∈ S u}.min ≤ t} = ⋃ u ∈ {u ∈ D | u ≤ t}, S u := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.min_eq_inf_withTop,
      Finset.inf_le_iff (WithTop.coe_lt_top t), Finset.mem_filter, Set.mem_iUnion,
      WithTop.coe_le_coe, exists_prop]
    grind
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun u hu ↦ ?_
  obtain ⟨huD, hut⟩ := Finset.mem_filter.1 hu
  exact ℱ.mono hut _ (hS u huD)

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

/-- The stopping σ-algebra of a stopping time grows with the filtration. Mathlib's
`MeasureTheory.IsStoppingTime.measurableSpace_mono` compares two times for the same filtration. -/
theorem measurableSpace_mono_filtration {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {ℱ 𝒢 : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (h : ℱ ≤ 𝒢) :
    hτ.measurableSpace ≤ (hτ.mono_filtration h).measurableSpace :=
  fun s hs ↦ ⟨iSup_mono h s hs.1, fun i ↦ h i _ (hs.2 i)⟩

/-- The supremum of a countable family of stopping times is a stopping time, for any filtration:
`{⨆ n, τ n ≤ i}` is the countable intersection of the events `{τ n ≤ i}`. -/
protected theorem iSup {ι Ω κ : Type*} [ConditionallyCompleteLinearOrderBot ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} [Countable κ] {τ : κ → Ω → WithTop ι}
    (hτ : ∀ n, IsStoppingTime ℱ (τ n)) :
    IsStoppingTime ℱ (fun ω ↦ ⨆ n, τ n ω) := by
  intro i
  simp_rw [iSup_le_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n ↦ hτ n i

/-- Rounding a stopping time up to a finite set `D` of times gives a stopping time: the least point
of `D` at or above `τ`, equal to `⊤` if there is none, is a stopping time for any filtration on a
linear order. -/
theorem finset_min_filter_le {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (D : Finset ι) :
    IsStoppingTime ℱ (fun ω ↦ ({x ∈ D | τ ω ≤ x} : Finset ι).min) := by
  classical
  exact D.isStoppingTime_min_filter (S := fun x ↦ {ω | τ ω ≤ x}) fun x _ ↦ hτ x

/-- The event `{τ < ⊤}` that a stopping time is finite is known at that stopping time, as soon as
the time index has a countable cofinal family. -/
protected theorem measurableSet_lt_top {ι Ω : Type*} [LinearOrder ι]
    [(Filter.atTop : Filter ι).IsCountablyGenerated] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω < ⊤} := by
  rw [← WithTop.iUnion_setOf_le_coe]
  exact @MeasurableSet.iUnion_of_monotone _ hτ.measurableSpace _ _ _ _ _
    (fun _ _ hst _ hω ↦ le_trans hω (WithTop.coe_le_coe.2 hst)) hτ.measurableSet_le'

/-- If `ξ` is known at the stopping time `τ`, then `ξ 1_{τ ≤ t}` is known at time `t`. -/
theorem stronglyMeasurable_indicator_le {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace E]
    [Zero E] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} {ξ : Ω → E}
    (hτ : IsStoppingTime ℱ τ) (hξ : StronglyMeasurable[hτ.measurableSpace] ξ) (t : ι) :
    StronglyMeasurable[ℱ t] ({ω | τ ω ≤ t}.indicator ξ) := by
  have hτt : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≤ t} := hτ.measurableSet_le' t
  refine (hξ.indicator hτt).stronglyMeasurable_of_measurableSpace_le_on hτt (fun A hA ↦ ?_)
    fun ω hω ↦ Set.indicator_of_notMem hω ξ
  have h := ((hτ.measurableSet _).1 hA).2 t
  rwa [Set.inter_right_comm, Set.inter_self] at h

/-- The stopping σ-algebra of the identically infinite stopping time is `⨆ t, ℱ t`. -/
@[simp]
theorem measurableSpace_top {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ι mΩ) :
    (isStoppingTime_top ℱ).measurableSpace = ⨆ t, ℱ t := by
  ext s
  simp [IsStoppingTime.measurableSet]

/-- An event of `⨆ t, ℱ t` on which the stopping time `τ` is infinite is known at `τ`. -/
theorem measurableSet_of_disjoint_lt_top {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {A : Set Ω}
    (hA : MeasurableSet[⨆ t, ℱ t] A) (hd : Disjoint A {ω | τ ω < ⊤}) :
    MeasurableSet[hτ.measurableSpace] A := by
  refine (hτ.measurableSet A).2 ⟨hA, fun i ↦ ?_⟩
  have h : A ∩ {ω | τ ω ≤ i} = ∅ :=
    (hd.mono_right fun _ hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top i)).inter_eq
  rw [h]
  exact @MeasurableSet.empty _ (ℱ i)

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

/-- For every time `T` there is a time `T'` such that every stopping time `σ` can be modified into
a stopping time `ρ` which is at most `T` only where `σ` is before `T'`, and which differs from `σ`
only where `σ` is at least every time, that is, where `σ` is `⊤` or the greatest time. The result
also covers a greatest `T`, where `σ = T` may have to be changed. -/
theorem _root_.MeasureTheory.Filtration.exists_forall_exists_isStoppingTime_lt_of_le
    {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
    {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ι mΩ) (T : ι) :
    ∃ T' : ι, ∀ σ : Ω → WithTop ι, IsStoppingTime 𝓕 σ → ∃ ρ : Ω → WithTop ι,
      IsStoppingTime 𝓕 ρ ∧ (∀ ω, ρ ω ≤ T → σ ω < T') ∧
        ∀ ω, ρ ω = σ ω ∨ ∀ t : ι, (t : WithTop ι) ≤ σ ω := by
  classical
  by_cases hmax : IsMax T
  swap
  -- If `T` is not the greatest time, take any later time `T'` and `ρ = σ`.
  · obtain ⟨T', hlt⟩ := not_isMax_iff.1 hmax
    exact ⟨T', fun σ hσ ↦
      ⟨σ, hσ, fun ω h ↦ h.trans_lt (WithTop.coe_lt_coe.2 hlt), fun _ ↦ .inl rfl⟩⟩
  -- If it is, take `T' = T`, and let `ρ` be `⊤` where `σ` has reached `T`.
  refine ⟨T, fun σ hσ ↦ ⟨{ω | σ ω < T}.piecewise σ fun _ ↦ ⊤,
    hσ.piecewise_top (hσ.measurableSet_lt' T), fun ω h ↦ ?_, fun ω ↦ ?_⟩⟩
  · by_contra hc
    simp [Set.piecewise, hc] at h
  · by_cases h : σ ω < T
    · exact .inl (Set.piecewise_eq_of_mem {ω | σ ω < T} _ _ h)
    exact .inr fun t ↦ (WithTop.coe_le_coe.2 (le_of_not_gt hmax.not_lt)).trans (not_lt.1 h)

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

/-- The event that a stopping time `τ` is after `a` and is followed by a point of a finite set `G`
before `b` is measurable. -/
theorem measurableSet_lt_and_exists_le {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (G : Finset ι) (a b : ι) :
    MeasurableSet {ω | a < τ ω ∧ ∃ u ∈ G, τ ω ≤ u ∧ u < b} := by
  have : {ω | a < τ ω ∧ ∃ u ∈ G, τ ω ≤ u ∧ u < b} =
      {ω | a < τ ω} ∩ ⋃ u ∈ {u ∈ G | u < b}, {ω | τ ω ≤ u} := by
    ext ω
    simp [and_assoc, and_comm, and_left_comm]
  rw [this]
  exact (ℱ.le a _ (hτ.measurableSet_gt a)).inter
    (Finset.measurableSet_biUnion _ fun u _ ↦ ℱ.le u _ (hτ.measurableSet_le u))

section RightContinuous

open Filter Set
open scoped Topology

variable {ι Ω κ : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [FirstCountableTopology ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  [ℱ.IsRightContinuous]

/-- For a right-continuous filtration on a first-countable conditionally complete linear order
with a bottom element, the infimum of countably many stopping times is a stopping time. Unlike
Mathlib's `MeasureTheory.IsStoppingTime.biInf`, the time set need not be densely ordered nor
without a greatest element, so this applies to `ℕ` and to closed intervals. -/
protected theorem biInf' {τ : κ → Ω → WithTop ι} {s : Set κ} (hs : s.Countable)
    (hτ : ∀ n ∈ s, IsStoppingTime ℱ (τ n)) :
    IsStoppingTime ℱ (fun ω ↦ ⨅ n ∈ s, τ n ω) := by
  have hlt (i : ι) : MeasurableSet[ℱ i] {ω | ⨅ n ∈ s, τ n ω < i} := by
    refine MeasurableSet.of_compl ?_
    rw [(_ : {ω | ⨅ n ∈ s, τ n ω < i}ᶜ = ⋂ n ∈ s, {ω | i ≤ τ n ω})]
    · exact .biInter hs fun n hn ↦ (hτ n hn).measurableSet_ge i
    · ext ω
      simp
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous' hlt fun i hi ↦ ?_
  -- At a time `i` isolated from the right, the infimum is at most `i` iff one of its terms is.
  have heq : {ω | ⨅ n ∈ s, τ n ω = i} =
      {ω | ⨅ n ∈ s, τ n ω < i}ᶜ ∩ ⋃ n ∈ s, {ω | τ n ω ≤ i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion, exists_prop, not_lt,
      ← WithTop.biInf_le_coe_iff_of_nhdsGT_eq_bot hi]
    exact le_antisymm_iff.trans and_comm
  rw [heq]
  exact (hlt i).compl.inter (.biUnion hs fun n hn ↦ hτ n hn i)

/-- For a right-continuous filtration on a first-countable conditionally complete linear order
with a bottom element, the infimum of a countable family of stopping times is a stopping time.
Unlike Mathlib's `MeasureTheory.IsStoppingTime.iInf`, the time set need not be densely ordered
nor without a greatest element. -/
protected theorem iInf' [Countable κ] {τ : κ → Ω → WithTop ι}
    (hτ : ∀ n, IsStoppingTime ℱ (τ n)) : IsStoppingTime ℱ (fun ω ↦ ⨅ n, τ n ω) := by
  simpa using IsStoppingTime.biInf' (s := univ) countable_univ fun n _ ↦ hτ n

end RightContinuous

end IsStoppingTime

section ConditionalExpectation

open Filter Set

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι m} {τ σ : Ω → WithTop ι} {f : Ω → E}

/-- If every event known at the stopping time `τ` is known at `min τ σ` once restricted to
`{τ ≤ σ}`, then an integrable random variable known at `τ` agrees on `{τ ≤ σ}` with its conditional
expectation given the past of the stopping time `σ`. The hypothesis holds for all stopping times if
time has a second-countable order topology (`IsStoppingTime.measurableSet_inter_le`); stating it
separately allows other criteria, which need no topology on time. -/
theorem condExp_stopping_time_ae_eq_restrict_le_of_measurableSet_inter_le
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    [SigmaFinite (μ.trim hσ.measurableSpace_le)]
    (hinter : ∀ s, MeasurableSet[hτ.measurableSpace] s →
      MeasurableSet[(hτ.min hσ).measurableSpace] (s ∩ {ω | τ ω ≤ σ ω}))
    (hf : StronglyMeasurable[hτ.measurableSpace] f) (hint : Integrable f μ) :
    μ[f | hσ.measurableSpace] =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}] f := by
  have hmin {t : Set Ω} (ht : MeasurableSet[hτ.measurableSpace] t) :=
    (hτ.measurableSet_min_iff hσ _).1 (hinter t ht)
  obtain ⟨hA, hB⟩ := hmin .univ
  rw [univ_inter] at hA hB
  refine condExp_ae_eq_restrict_of_aestronglyMeasurable_indicator hσ.measurableSpace_le hint hB
    (StronglyMeasurable.aestronglyMeasurable ?_)
  refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hA
    (fun t ht ↦ ?_) (hf.indicator hA) (fun ω hω ↦ indicator_of_notMem hω _)
  have h := (hmin ht).2
  rwa [inter_right_comm, inter_self] at h

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- An integrable random variable which is known at the stopping time `τ` is also known at the
stopping time `σ` on the event `{τ ≤ σ}`: there it agrees with its conditional expectation given
the past of `σ`. -/
theorem condExp_stopping_time_ae_eq_restrict_le_of_stronglyMeasurable (hτ : IsStoppingTime ℱ τ)
    (hσ : IsStoppingTime ℱ σ) [SigmaFinite (μ.trim hσ.measurableSpace_le)]
    (hf : StronglyMeasurable[hτ.measurableSpace] f) (hint : Integrable f μ) :
    μ[f | hσ.measurableSpace] =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}] f :=
  condExp_stopping_time_ae_eq_restrict_le_of_measurableSet_inter_le hτ hσ
    (hτ.measurableSet_inter_le hσ) hf hint

/-- For a random variable known at the stopping time `τ`, conditioning on the past of a stopping
time `σ` is the same as conditioning on the past of `min σ τ`. -/
theorem condExp_min_stopping_time_ae_eq_of_stronglyMeasurable (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) [SigmaFinite (μ.trim (hσ.min hτ).measurableSpace_le)]
    (hf : StronglyMeasurable[hτ.measurableSpace] f) :
    μ[f | (hσ.min hτ).measurableSpace] =ᵐ[μ] μ[f | hσ.measurableSpace] := by
  by_cases hint : Integrable f μ
  swap
  · rw [condExp_of_not_integrable hint, condExp_of_not_integrable hint]
  have hmin : (hσ.min hτ).measurableSpace = (hτ.min hσ).measurableSpace := by
    rw [hσ.measurableSpace_min hτ, hτ.measurableSpace_min hσ, inf_comm]
  have : SigmaFinite (μ.trim (hτ.min hσ).measurableSpace_le) := sigmaFiniteTrim_mono _ hmin.le
  have : SigmaFinite (μ.trim hσ.measurableSpace_le) :=
    sigmaFiniteTrim_mono _ (hσ.measurableSpace_min hτ ▸ inf_le_left)
  have : SigmaFinite (μ.trim hτ.measurableSpace_le) :=
    sigmaFiniteTrim_mono _ (hτ.measurableSpace_min hσ ▸ inf_le_left)
  refine ae_of_ae_restrict_of_ae_restrict_compl {ω | σ ω ≤ τ ω}
    (condExp_min_stopping_time_ae_eq_restrict_le hσ hτ) ?_
  have hle : μ[f | (hσ.min hτ).measurableSpace] =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}]
      μ[f | hσ.measurableSpace] := by
    rw [hmin]
    refine (condExp_min_stopping_time_ae_eq_restrict_le hτ hσ).trans ?_
    rw [condExp_of_stronglyMeasurable hτ.measurableSpace_le hf hint]
    exact (condExp_stopping_time_ae_eq_restrict_le_of_stronglyMeasurable hτ hσ hf hint).symm
  refine ae_mono (Measure.restrict_mono_set μ fun ω hω ↦ ?_) hle
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
  exact hω.le

/-- **Tower property** at two stopping times, which need not be comparable: conditioning on the past
of `τ` and then on the past of `σ` is conditioning on the past of `min σ τ`. -/
theorem condExp_condExp_stopping_time_ae_eq (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    [SigmaFinite (μ.trim (hσ.min hτ).measurableSpace_le)] :
    μ[μ[f | hτ.measurableSpace] | hσ.measurableSpace] =ᵐ[μ]
      μ[f | (hσ.min hτ).measurableSpace] :=
  have hle := (hσ.min hτ).measurableSpace_mono hτ fun _ ↦ min_le_right _ _
  have : SigmaFinite (μ.trim hτ.measurableSpace_le) := sigmaFiniteTrim_mono _ hle
  (condExp_min_stopping_time_ae_eq_of_stronglyMeasurable hσ hτ
    stronglyMeasurable_condExp).symm.trans (condExp_condExp_of_le hle hτ.measurableSpace_le)

end ConditionalExpectation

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

/-- Stopping a path without jumps, at any random time, gives a path without jumps. -/
theorem TauCeti.HasNoJumps.stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [TopologicalSpace E]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} (hX : HasNoJumps (X · ω)) :
    HasNoJumps (MeasureTheory.stoppedProcess X τ · ω) := by
  cases hτ : τ ω with
  | top => simpa [MeasureTheory.stoppedProcess, hτ] using hX
  | coe u =>
    simpa only [MeasureTheory.stoppedProcess, hτ, ← WithTop.coe_min, WithTop.untopA,
      WithTop.untopD_coe] using hX.comp_min_const u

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

/-- Pointwise evaluation of a stopped process. -/
theorem stoppedProcess_apply {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    (u : ι → Ω → E) (τ : Ω → WithTop ι) (i : ι) (ω : Ω) :
    stoppedProcess u τ i ω = u (min (i : WithTop ι) (τ ω)).untopA ω := rfl

/-- A process stopped at a deterministic time `T` takes at time `t` its value at `min t T`. -/
@[simp]
theorem stoppedProcess_const_coe {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] (u : ι → Ω → E)
    (T t : ι) :
    stoppedProcess u (fun _ ↦ (T : WithTop ι)) t = u (min t T) := by
  ext ω
  rw [stoppedProcess_apply, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]

/-- The stopped value of a process restricted to a set of sample points is the restriction of its
stopped value. -/
theorem stoppedValue_indicator {ι Ω E : Type*} [Nonempty ι] [Zero E] (u : ι → Ω → E)
    (τ : Ω → WithTop ι) (s : Set Ω) :
    stoppedValue (fun i ↦ s.indicator (u i)) τ = s.indicator (stoppedValue u τ) := by
  ext ω
  by_cases hω : ω ∈ s <;> simp [stoppedValue, hω]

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

/-- Stopping a jointly strongly measurable process at a measurable random time gives a jointly
strongly measurable process. The random time need not be a stopping time. -/
theorem StronglyMeasurable.uncurry_stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    [BorelSpace ι] {_ : MeasurableSpace Ω} [TopologicalSpace E] {X : ι → Ω → E}
    {τ : Ω → WithTop ι} (hX : StronglyMeasurable (Function.uncurry X)) (hτ : Measurable τ) :
    StronglyMeasurable (Function.uncurry (stoppedProcess X τ)) := by
  have h : Function.uncurry (stoppedProcess X τ) =
      Function.uncurry X ∘ fun p ↦ ((min (p.1 : WithTop ι) (τ p.2)).untopA, p.2) := by
    ext ⟨t, ω⟩
    simp only [Function.uncurry_apply_pair, Function.comp_apply, stoppedProcess_apply]
  rw [h]
  exact hX.comp_measurable
    ((measurable_fst.withTop_coe.min (hτ.comp measurable_snd)).untopA.prodMk measurable_snd)

/-- Before a deterministic time `j`, stopping at `min j τ` is the same as stopping at `τ`. -/
theorem stoppedProcess_min_eq_stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    (X : ι → Ω → E) (τ : Ω → WithTop ι) {i j : ι} (hij : i ≤ j) :
    stoppedProcess X (fun ω ↦ min (j : WithTop ι) (τ ω)) i = stoppedProcess X τ i := by
  ext ω
  simp only [stoppedProcess, ← min_assoc, min_eq_left (WithTop.coe_le_coe.mpr hij)]

end MeasureTheory

/-- Stopping preserves monotonicity of a path, without any measurability or stopping-time
assumption on the random time. -/
theorem Monotone.stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] [Preorder E]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} (hX : Monotone (X · ω)) :
    Monotone (MeasureTheory.stoppedProcess X τ · ω) := by
  simp only [MeasureTheory.stoppedProcess_apply]
  exact hX.comp (τ ω).monotone_untopA_min_coe

/-- Stopping a process restricted to an event preserves monotonicity of a path whose values are
ordered with `0`, as the restricted path is either the original one or identically `0`. -/
theorem Monotone.stoppedProcess_indicator {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [Preorder E] [Zero E] {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω}
    (hX : Monotone (X · ω)) (s : Set Ω) :
    Monotone (MeasureTheory.stoppedProcess (fun t ↦ s.indicator (X t)) τ · ω) := by
  by_cases hω : ω ∈ s
  · simpa [MeasureTheory.stoppedProcess_indicator_comm, hω] using hX.stoppedProcess (τ := τ)
  · simp [MeasureTheory.stoppedProcess_indicator_comm, hω, monotone_const]

/-- Stopping preserves right continuity of a path, without any measurability or stopping-time
assumption on the random time. -/
theorem IsRightContinuous.stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} (hX : IsRightContinuous (X · ω)) :
    IsRightContinuous (MeasureTheory.stoppedProcess X τ · ω) :=
  fun t ↦ (hX t).stoppedProcess

namespace MeasureTheory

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

/-- If a property holds almost surely on `{τ ≤ t}` for every time `t`, then it holds almost surely
on `{τ < ∞}`. The time index is directed with a countable cofinal family, and the random time `τ`
need be neither measurable nor a stopping time. -/
theorem ae_imp_of_forall_ae_le_imp {ι Ω : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {τ : Ω → WithTop ι} {p : Ω → Prop} (h : ∀ t : ι, ∀ᵐ ω ∂μ, τ ω ≤ t → p ω) :
    ∀ᵐ ω ∂μ, τ ω < ⊤ → p ω := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
  filter_upwards [ae_all_iff.2 fun n ↦ h (u n)] with ω hω hfin
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
  obtain ⟨n, hn⟩ := (hu.eventually (eventually_ge_atTop s)).exists
  exact hω n (hs ▸ WithTop.coe_le_coe.2 hn)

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

/-- An almost everywhere measurable random time which is almost surely bounded by a deterministic
time is integrable under any finite measure. -/
theorem integrable_untopA_of_le {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (hτ : AEMeasurable τ P)
    (hb : ∀ᵐ ω ∂P, τ ω ≤ t) : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P :=
  (integrable_untopA_const_min hτ t).congr <| hb.mono fun ω hω ↦ by simp only [min_eq_right hω]

/-- Let almost everywhere measurable random times converge almost surely, and let one deterministic
time bound them all almost surely. Then, under a finite measure, their means converge to the mean of
the limit. -/
theorem tendsto_integral_untopA_of_le {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0} {t : ℝ≥0}
    (hσ : ∀ n, AEMeasurable (σ n) P) (hb : ∀ n, ∀ᵐ ω ∂P, σ n ω ≤ t)
    (hlim : ∀ᵐ ω ∂P, Tendsto (σ · ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n ↦ ∫ ω, ((σ n ω).untopA : ℝ) ∂P) atTop (𝓝 (∫ ω, ((τ ω).untopA : ℝ) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (t : ℝ))
    (fun n ↦ (integrable_untopA_of_le (hσ n) (hb n)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ (hb n).mono fun ω hω ↦ ?_) ?_
  · simpa using WithTop.untopA_le hω
  · filter_upwards [ae_all_iff.2 hb, hlim] with ω hω hlimω
    have hτ : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (le_of_tendsto' hlimω hω)
    exact (NNReal.continuous_coe.tendsto _).comp ((WithTop.tendsto_untopA hτ).comp hlimω)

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
