/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import TauCeti.Probability.Process.Progressive
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Probability.Process.Stopping
import TauCeti.Algebra.Notation.Indicator
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.Order.WithTop

/-!
# Adapted representatives of local processes and filtration enlargement

A native local property controls the stopped processes `MeasureTheory.stopIndicator (τ n) X`.
It does not force literal adaptation of `X` on exceptional sample points.
When those stopped processes are strongly adapted, we construct a strongly adapted
representative agreeing with `X` simultaneously at every time almost surely.
In particular this applies to local martingales, without completing the filtration
or assuming any path regularity or integrability of the initial value.

The key observation is stronger than fixed-time convergence: on one common full-measure event,
the native stopped stages eventually equal the original path on each bounded initial time
interval. A measurable choice of their eventual value, wherever there is one, therefore gives
the adapted representative, for values in any pseudometrizable space. Any almost-sure path
property, such as continuity, transfers along this simultaneous-time equality. This does not by
itself assert that the new representative satisfies the original local property: stopping a
merely adapted replacement at a general stopping time requires additional measurability.

In particular the value of such a process at time `t` is almost everywhere equal to a function which
is strongly measurable for the past of `t` (`ProbabilityTheory.Locally.aestronglyMeasurable`), and
the running supremum of the norm is almost everywhere measurable if almost every path is
right-continuous and the time axis is second-countable
(`ProbabilityTheory.Locally.aemeasurable_iSup_le_eNorm`).

For any pre-localizing sequence or native local property, the stopped stages converge almost
surely at each fixed time to the original process
(`ProbabilityTheory.IsPreLocalizingSequence.ae_tendsto_stopIndicator`,
`ProbabilityTheory.Locally.ae_tendsto_stopIndicator_localSeq`).

Cutting localizing times off at the initial time outside increasing, exhausting initial events
preserves localization (`ProbabilityTheory.IsLocalizingSequence.piecewise_bot`). The corresponding
indicator-restricted stopped stages suffice to establish any local property
(`ProbabilityTheory.IsLocalizingSequence.locally_of_indicator`). In particular, a process
constant in time, whose value `f` is strongly measurable with respect to the initial σ-algebra, has
locally every property which holds for all the bounded processes `1_{‖f‖ ≤ n} f`
(`ProbabilityTheory.locally_const_of_stronglyMeasurable`). If, for every process with a property
`p`, the process constant in time equal to its initial value has a property `q`, then, for every
process which has `p` locally, the process constant in time equal to its initial value has `q`
locally (`ProbabilityTheory.Locally.const_bot`).

On a complete filtration, random times almost surely equal to `⊤` form a localizing sequence
(`ProbabilityTheory.isLocalizingSequence_of_ae_eq_top`).

Deterministic times increasing to infinity form a localizing sequence
(`MeasureTheory.Filtration.isLocalizingSequence_const`,
`ProbabilityTheory.isLocalizingSequence_coe`). On every nonempty time set with a countable cofinal
subset, with or without a greatest element, some localizing sequence consists of deterministic
times, each of which cuts the times at a time of the index
(`ProbabilityTheory.exists_isLocalizingSequence_const`), and these times can be chosen greater than
a given element (`ProbabilityTheory.exists_isLocalizingSequence_const_min_eq`). Hence, if `atTop` is
countably generated on a time index with a bottom element, a process which has locally a property
`p` has locally every property which holds for the processes with `p` frozen at a deterministic time
(`ProbabilityTheory.Locally.mono_of_comp_min`). In particular, a process `X` has locally every
property which holds for `X` frozen at each deterministic time
(`ProbabilityTheory.locally_of_forall_min`).

Joint strong measurability of a process is stable under stopping
(`MeasureTheory.Filtration.isStable_stronglyMeasurable_uncurry`).

For strongly progressive processes with almost-surely continuous or right-continuous paths,
adding these regularity requirements to any local property does not change locality.

Stopping a strongly adapted process with right-continuous paths gives a strongly adapted process
(`MeasureTheory.StronglyAdapted.stopIndicator`); for a stopping time with countable range no
regularity is needed (`MeasureTheory.StronglyAdapted.stopIndicator_of_countable_range`). Without
adaptedness, stopping a process with right-continuous paths preserves the strong measurability of
its values (`MeasureTheory.stronglyMeasurable_stopIndicator`), and there is an almost everywhere
version (`MeasureTheory.aestronglyMeasurable_stopIndicator`). If the
paths are right-continuous and nondecreasing and the process is integrable at every time, then so
is the stopped process
(`MeasureTheory.StronglyAdapted.integrable_stopIndicator_of_monotone`), so these processes form a
stable class
(`MeasureTheory.Filtration.isStable_stronglyAdapted_monotone_isRightContinuous_integrable`).

Enlarging a filtration preserves its localizing sequences. The stopping-time property
transports to the larger filtration, while monotonicity and divergence are unchanged.
An absolutely continuous change of measure also preserves localizing sequences, since their
stopping-time conditions do not involve the measure and their path conditions hold almost surely.
This does not assert preservation of the martingale property of stopped processes.

The following localization lemmas need neither a densely ordered time set nor the absence of a
greatest element, so they cover `ℕ`, `ℝ≥0`, closed intervals and finite chains.

* On a first-countable conditionally complete linear order with a bottom element and a
  right-continuous filtration, the nondecreasing lower envelope of a pre-localizing sequence is
  localizing (`ProbabilityTheory.IsPreLocalizingSequence.isLocalizingSequence_biInf'`), so a stable
  property holding for the indicator-restricted stopped stages of a process along a pre-localizing
  sequence holds locally for that process
  (`ProbabilityTheory.IsStable.locally_of_isPreLocalizingSequence'`). The localizing sequence can
  be chosen nondecreasing at every sample point, not only almost surely
  (`ProbabilityTheory.IsStable.exists_monotone_localSeq`).
* On a second-countable linear order and for an s-finite measure, pre-localizing sequences admit a
  diagonal extraction
  (`ProbabilityTheory.IsPreLocalizingSequence.isPrelocalizingSequence_inf_extraction`, and
  `ProbabilityTheory.IsLocalizingSequence.isPrelocalizingSequence_inf_extraction'` for localizing
  sequences).
* On a second-countable conditionally complete linear order with a bottom element, for a
  right-continuous filtration and an s-finite measure, localizing a stable property twice is
  localizing it once (`ProbabilityTheory.IsStable.locally_locally_iff'`), with the induction
  principles `ProbabilityTheory.IsStable.locally_induction'` and
  `ProbabilityTheory.IsStable.locally_induction₂'`.

On a complete filtration indexed by a linear order with a bottom element, the localizing sequence of
a stable property which holds locally can also be chosen nondecreasing at every sample point
(`ProbabilityTheory.IsStable.exists_monotone_localSeq_of_isComplete`). Neither right-continuity of
the filtration nor conditional completeness of the order is needed there.

If two properties are stable, then so is that of being indistinguishable from a sum of processes
satisfying them (`ProbabilityTheory.IsStable.exists_indist_add`).

Along a pre-localizing sequence `τ` for a finite measure, the measure of `{τ n ≤ T}` tends to `0`
for every time `T` (`ProbabilityTheory.IsPreLocalizingSequence.tendsto_measure_le`). Conversely, if
the time order has countable cofinality, then by the Borel–Cantelli lemma, stopping times which
exceed any given time outside events of arbitrarily small measure can be arranged into a
pre-localizing sequence
(`ProbabilityTheory.exists_isPreLocalizingSequence_of_forall_exists_measure_le`). Hence, on a
first-countable conditionally complete linear order with a bottom element and countable cofinality,
and for a right-continuous filtration, a stable property holds locally as soon as, for every time
`T`, it holds for `1_{σ > ⊥} X^σ` with stopping times `σ` for which `{σ ≤ T}` has arbitrarily small
measure
(`ProbabilityTheory.IsStable.locally_of_forall_exists_measure_le`), and for a finite measure this
characterizes locality (`ProbabilityTheory.IsStable.locally_iff_forall_exists_measure_le`).

The primed lemmas generalize the unprimed Mathlib ones. Those all assume a time set without a
greatest element; all but the diagonal extraction also assume it densely ordered; and the
extraction, the idempotence and the induction principles assume a finite measure.

## Provenance

The proofs of the general-index localization lemmas adapt those of the corresponding lemmas of
Mathlib's `Mathlib.Probability.Process.LocalProperty`, by Rémy Degenne and Kexing Ying.
The construction of a pre-localizing sequence by the Borel–Cantelli lemma is adapted from the
localization step of the Bichteler–Dellacherie theorem in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, copyright 2026 Rémy Degenne.

The statement of `ProbabilityTheory.IsStable.exists_monotone_localSeq` follows brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/LocalizingSequence.lean` by Rémy Degenne and Kexing Ying. No code
was copied.

The statement of `locally_const_of_stronglyMeasurable` follows brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/Locally.lean`, by Rémy Degenne and Kexing Ying.
`isLocalizingSequence_of_ae_eq_top` generalizes `isLocalizingSequence_localizingSequenceOfProp` of
the file `BrownianMotion/StochasticIntegral/LocalizingSequence.lean` of the same project, by the
same authors. The proofs of these two results were written for this file from the mathematics.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, §5, for local martingales and their localization.

## Provenance

`MeasureTheory.Filtration.isStable_stronglyMeasurable_uncurry` is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/ClassD.lean`.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- An absolutely continuous change of measure preserves a pre-localizing sequence. No
finiteness of either measure is needed. -/
theorem IsPreLocalizingSequence.mono_ac {ι Ω : Type*} [Preorder ι]
    [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {P Q : Measure Ω} {τ : ℕ → Ω → WithTop ι}
    (hτ : IsPreLocalizingSequence ℱ τ P) (hQP : Q ≪ P) :
    IsPreLocalizingSequence ℱ τ Q :=
  ⟨hτ.isStoppingTime, hQP.ae_le hτ.tendsto_top⟩

/-- An absolutely continuous change of measure preserves a native localizing sequence,
including its almost-sure monotonicity. It need not preserve any localized martingale identities. -/
theorem IsLocalizingSequence.mono_ac {ι Ω : Type*} [Preorder ι]
    [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {P Q : Measure Ω} {τ : ℕ → Ω → WithTop ι}
    (hτ : IsLocalizingSequence ℱ τ P) (hQP : Q ≪ P) :
    IsLocalizingSequence ℱ τ Q :=
  ⟨hτ.toIsPreLocalizingSequence.mono_ac hQP, hQP.ae_le hτ.mono⟩

/-- Deterministic times, possibly infinite, which are nondecreasing and tend to `⊤` form a
localizing sequence for every filtration. -/
theorem _root_.MeasureTheory.Filtration.isLocalizingSequence_const {ι Ω : Type*} [Preorder ι]
    [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} (ℱ : Filtration ι mΩ)
    (P : Measure Ω) {T : ℕ → WithTop ι} (hT : Monotone T) (hT_top : Tendsto T atTop (𝓝 ⊤)) :
    IsLocalizingSequence ℱ (fun n _ ↦ T n) P where
  isStoppingTime n := by simp [IsStoppingTime]
  tendsto_top := .of_forall fun _ ↦ hT_top
  mono := .of_forall fun _ ↦ hT

/-- Deterministic times increasing beyond every bound form a localizing sequence for every
filtration, on a time index without greatest element. -/
theorem isLocalizingSequence_coe {ι Ω : Type*} [LinearOrder ι] [NoMaxOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} (ℱ : Filtration ι mΩ)
    (P : Measure Ω) {v : ℕ → ι} (hv : Monotone v) (hv_top : Tendsto v atTop atTop) :
    IsLocalizingSequence ℱ (fun n _ ↦ (v n : WithTop ι)) P :=
  ℱ.isLocalizingSequence_const P (WithTop.coe_mono.comp hv) (WithTop.tendsto_coe_atTop.comp hv_top)

/-- If `atTop` is countably generated, then for every filtration, measure and time `i` there are
deterministic times `T n > i` which form a localizing sequence, each of them truncating the time
index at one of its elements. The index may have a greatest element. -/
theorem exists_isLocalizingSequence_const_min_eq {ι Ω : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [(atTop : Filter ι).IsCountablyGenerated]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ι mΩ) (P : Measure Ω) (i : ι) :
    ∃ T : ℕ → WithTop ι, IsLocalizingSequence ℱ (fun n _ ↦ T n) P ∧ (∀ n, i < T n) ∧
      ∀ n, ∃ w : ι, ∀ t : ι, min (t : WithTop ι) (T n) = (min w t : ι) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨T, hT_mono, hT_top, hT⟩ := WithTop.exists_monotone_tendsto_top_min_eq (ι := ι)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT_top.eventually (lt_mem_nhds (WithTop.coe_lt_top i)))
  exact ⟨fun n ↦ T (n + N), ℱ.isLocalizingSequence_const P (hT_mono.comp (add_left_mono (a := N)))
      (hT_top.comp (tendsto_add_atTop_nat N)),
    fun n ↦ hN _ (Nat.le_add_left N n), fun n ↦ hT _⟩

/-- If `atTop` on a nonempty time set `ι` is countably generated, there is a localizing sequence of
deterministic times `T n` such that, for each `n`, taking the minimum with `T n` is taking the
minimum with an element of `ι`. The time set may have a greatest element. -/
theorem exists_isLocalizingSequence_const {ι Ω : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [(atTop : Filter ι).IsCountablyGenerated]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ι mΩ) (P : Measure Ω) :
    ∃ T : ℕ → WithTop ι, IsLocalizingSequence ℱ (fun n _ ↦ T n) P ∧
      ∀ n, ∃ w : ι, ∀ t : ι, min (t : WithTop ι) (T n) = (min w t : ι) := by
  obtain ⟨T, hT, -, hTw⟩ := exists_isLocalizingSequence_const_min_eq ℱ P (Classical.arbitrary ι)
  exact ⟨T, hT, hTw⟩

/-- Cutting a localizing sequence off at the initial time outside increasing initial-measurable
events which eventually contain almost every sample point preserves localization. -/
theorem IsLocalizingSequence.piecewise_bot {ι Ω : Type*} [Preorder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {P : Measure Ω} {τ : ℕ → Ω → WithTop ι}
    (hτ : IsLocalizingSequence ℱ τ P) {A : ℕ → Set Ω} [∀ n, DecidablePred (· ∈ A n)]
    (hA : ∀ n, MeasurableSet[ℱ ⊥] (A n)) (hmono : Monotone A)
    (hexhaust : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n) :
    IsLocalizingSequence ℱ (fun n ↦ (A n).piecewise (τ n) (fun _ ↦ ⊥)) P := by
  refine ⟨⟨fun n ↦ ?_, ?_⟩, ?_⟩
  · exact (hτ.isStoppingTime n).piecewise_of_le (isStoppingTime_const ℱ ⊥)
      (i := ⊥) (by simp) (by simp) (hA n)
  · filter_upwards [hτ.tendsto_top, hexhaust] with ω hω hlarge
    exact hω.congr' (hlarge.mono fun n hn ↦ by simp [hn])
  · filter_upwards [hτ.mono] with ω hω n m hnm
    by_cases hn : ω ∈ A n
    · have hm : ω ∈ A m := hmono hnm hn
      simpa [Set.piecewise, hn, hm] using hω hnm
    · simp [Set.piecewise, hn]

/-- On a complete filtration, random times which are almost surely equal to `⊤` form a localizing
sequence. -/
theorem isLocalizingSequence_of_ae_eq_top {ι Ω : Type*} [Preorder ι]
    [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {P : Measure Ω} [ℱ.IsComplete P] {τ : ℕ → Ω → WithTop ι}
    (hτ : ∀ n, ∀ᵐ ω ∂P, τ n ω = ⊤) : IsLocalizingSequence ℱ τ P where
  isStoppingTime n := ((isLocalizingSequence_const_top ℱ P).isStoppingTime n).congr_ae (hτ n)
  tendsto_top := by
    filter_upwards [ae_all_iff.2 hτ] with ω hω
    simp only [hω, tendsto_const_nhds]
  mono := by
    filter_upwards [ae_all_iff.2 hτ] with ω hω n m _
    simp only [hω, le_refl]

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} {P : Measure Ω} {τ : ℕ → Ω → WithTop ι}
  {X : ι → Ω → E} [Zero E]

/-- To establish a native local property, it suffices to establish it for stopped stages
restricted to increasing, exhausting initial-measurable events. The localizers are cut off
at the initial time outside those events, without any sigma-finiteness assumption. -/
theorem IsLocalizingSequence.locally_of_indicator (hτ : IsLocalizingSequence ℱ τ P)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[ℱ ⊥] (A n)) (hmono : Monotone A)
    (hexhaust : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n) {p : (ι → Ω → E) → Prop}
    (hp : ∀ n, p (fun t ↦ (A n).indicator (stopIndicator (τ n) X t))) :
    Locally p ℱ X P := by
  classical
  refine locally_iff_stopIndicator.mpr
    ⟨_, hτ.piecewise_bot hA hmono hexhaust, fun n ↦ ?_⟩
  convert hp n using 1
  ext t ω
  by_cases hω : ω ∈ A n <;> simp [stopIndicator_apply, hω]

/-- Suppose that `atTop` is countably generated, and that freezing a process with the property `p`
at any deterministic time `w` gives a process with the property `q`. Then every process which has
`p` locally has `q` locally. -/
theorem Locally.mono_of_comp_min [(atTop : Filter ι).IsCountablyGenerated]
    {p q : (ι → Ω → E) → Prop} (hX : Locally p ℱ X P)
    (hpq : ∀ Y, p Y → ∀ w : ι, q fun t ↦ Y (min w t)) : Locally q ℱ X P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  obtain ⟨T, hT_loc, hT_gt, hT⟩ := exists_isLocalizingSequence_const_min_eq ℱ P ⊥
  refine locally_iff_stopIndicator.2 ⟨_, hT_loc.min hτ, fun n ↦ ?_⟩
  obtain ⟨w, hw⟩ := hT n
  have hstage : stopIndicator (min (fun n _ ↦ T n) τ n) X =
      stopIndicator (fun _ ↦ T n) (stopIndicator (τ n) X) :=
    (stopIndicator_stopIndicator _ _ _).symm
  rw [hstage]
  have hbot : ⊥ < T n := by simpa only [WithTop.coe_bot] using hT_gt n
  rw [stopIndicator_const_of_min_eq hbot hw]
  exact hpq _ (h n) w

/-- If a process `X` has locally the property `p`, and the constant process `fun _ ↦ Y ⊥` has the
property `q` for every `Y` with the property `p`, then the process constant in time equal to the
initial value of `X` has locally the property `q`. -/
theorem Locally.const_bot {p q : (ι → Ω → E) → Prop} (hX : Locally p ℱ X P)
    (hpq : ∀ Y, p Y → q fun _ ↦ Y ⊥) : Locally q ℱ (fun _ ↦ X ⊥) P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  simpa only [stopIndicator_const, stopIndicator_bot] using hpq _ (h n)

/-- A process constant in time, whose value `f` is `ℱ ⊥`-strongly measurable, has locally every
property which holds for the bounded processes `1_{‖f‖ ≤ n} f`. No integrability of `f` is
needed. -/
theorem locally_const_of_stronglyMeasurable {F : Type*} [SeminormedAddCommGroup F]
    {p : (ι → Ω → F) → Prop} {f : Ω → F} (hf : StronglyMeasurable[ℱ ⊥] f)
    (hp : ∀ n : ℕ, p fun _ ↦ {ω | ‖f ω‖ ≤ n}.indicator f) :
    Locally p ℱ (fun _ ↦ f) P := by
  refine (isLocalizingSequence_const_top ℱ P).locally_of_indicator
    (A := fun n : ℕ ↦ {ω | ‖f ω‖ ≤ n}) (fun n ↦ hf.norm.measurable measurableSet_Iic)
    ((Set.monotone_preimage (f := fun ω ↦ ‖f ω‖)).comp Nat.mono_cast.Iic)
    (ae_of_all _ fun ω ↦ tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖f ω‖) fun n ↦ ?_
  simpa using hp n

/-- If `atTop` is countably generated on the time index, a process `X` has a property locally as
soon as all the processes `t ↦ X (min w t)`, for deterministic times `w`, have it. -/
theorem locally_of_forall_min [(atTop : Filter ι).IsCountablyGenerated]
    {p : (ι → Ω → E) → Prop} (h : ∀ w : ι, p fun t ↦ X (min w t)) : Locally p ℱ X P :=
  (Locally.of_prop (p := fun Y ↦ ∀ w : ι, p fun t ↦ Y (min w t)) h).mono_of_comp_min fun _ hY ↦ hY

/-- On one common full-measure event, native stopped stages along a localizing sequence
are eventually equal to the original path on each bounded initial time interval.
The same index works for every time in that interval, including the initial time. -/
theorem IsPreLocalizingSequence.ae_eventually_eqOn_stopIndicator
    (hτ : IsPreLocalizingSequence ℱ τ P) :
    ∀ᵐ ω ∂P, ∀ T : ι, ∀ᶠ n in atTop,
      Set.EqOn (fun t ↦ stopIndicator (τ n) X t ω) (fun t ↦ X t ω) (Set.Iic T) := by
  filter_upwards [hτ.tendsto_top] with ω hω
  intro T
  have hevent : ∀ᶠ n in atTop, (T : WithTop ι) < τ n ω :=
    hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))
  filter_upwards [hevent] with n hn
  intro t ht
  exact stopIndicator_apply_of_lt ((WithTop.coe_le_coe.mpr ht).trans_lt hn)

/-- If a process locally has a property implying strong adaptation, it has a strongly
adapted representative equal to it at all times outside one common null set.

For a local martingale, take `hp := fun _ h ↦ h.stronglyAdapted`. No continuity,
usual-filtration condition, finite-measure condition, or initial moment is required.
The conclusion is indistinguishability, not literal adaptation of the original process. -/
theorem Locally.exists_stronglyAdapted_ae_eq [TopologicalSpace E]
    [PseudoMetrizableSpace E] {p : (ι → Ω → E) → Prop}
    (hX : Locally p ℱ X P) (hp : ∀ Y, p Y → StronglyAdapted ℱ Y) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  choose Y hY hYX using fun t ↦ exists_stronglyMeasurable_eq_of_eventually_eq
    fun n ↦ hp _ (hX.stopIndicator_localSeq n) t
  refine ⟨Y, hY, ?_⟩
  filter_upwards [hX.isLocalizingSequence_localSeq.toIsPreLocalizingSequence
    |>.ae_eventually_eqOn_stopIndicator (X := X)] with ω hω t
  exact hYX t ω _ ((hω t).mono fun n hn ↦ hn Set.self_mem_Iic)

/-- On a complete filtration, a stable property which holds locally holds along a localizing
sequence which is nondecreasing at every sample point, not only almost surely. Unlike in
`ProbabilityTheory.IsStable.exists_monotone_localSeq`, the filtration need not be right-continuous:
the localizing sequence is set to `⊥` on the null event where it is not nondecreasing. -/
theorem IsStable.exists_monotone_localSeq_of_isComplete [ℱ.IsComplete P]
    {p : (ι → Ω → E) → Prop} (hp : IsStable ℱ p) (hX : Locally p ℱ X P) :
    ∃ τ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ τ P ∧ (∀ ω, Monotone (τ · ω)) ∧
      ∀ n, p (stopIndicator (τ n) X) := by
  classical
  have hτ := hX.isLocalizingSequence_localSeq
  let G : Set Ω := {ω | Monotone (hX.localSeq · ω)}
  have hG : MeasurableSet[ℱ ⊥] G :=
    Filtration.IsComplete.measurableSet_of_ae_eq MeasurableSet.univ
      (eventuallyEqSet_univ.2 hτ.mono)
  have hσ := hτ.piecewise_bot (A := fun _ ↦ G) (fun _ ↦ hG) monotone_const
    (hτ.mono.mono fun _ hω ↦ .of_forall fun _ ↦ hω)
  refine ⟨_, hσ, fun ω ↦ ?_, fun n ↦ hp.stopIndicator_of_le (hσ.isStoppingTime n) (fun ω ↦ ?_)
    (hX.stopIndicator_localSeq n)⟩
  · by_cases hω : ω ∈ G
    · have hmono : Monotone (hX.localSeq · ω) := hω
      simpa only [G.piecewise_eq_of_mem _ _ hω] using hmono
    · simpa only [G.piecewise_eq_of_notMem _ _ hω] using monotone_const
  · by_cases hω : ω ∈ G <;> simp [hω]

/-- If a process locally has a property implying strong adaptation, its value at time `t` is almost
everywhere equal to an `ℱ t`-strongly measurable function, although the process need not be adapted.
For a local martingale, take `hp := fun _ h ↦ h.stronglyAdapted`. The state space need not be
complete. -/
theorem Locally.aestronglyMeasurable [TopologicalSpace E] [PseudoMetrizableSpace E]
    {p : (ι → Ω → E) → Prop} (hX : Locally p ℱ X P) (hp : ∀ Y, p Y → StronglyAdapted ℱ Y) (t : ι) :
    AEStronglyMeasurable[ℱ t] (X t) P :=
  let ⟨Y, hY, hYX⟩ := hX.exists_stronglyAdapted_ae_eq hp
  ⟨Y t, hY t, hYX.mono fun _ h ↦ (h t).symm⟩

/-- The running supremum `⨆ t ≤ T, ‖X t ω‖ₑ` of a process which locally has a property implying
strong adaptation, and whose paths are almost surely right-continuous before `T`, is almost
everywhere measurable, for a second-countable time axis. For a local martingale, take
`hp := fun _ h ↦ h.stronglyAdapted`. -/
protected theorem Locally.aemeasurable_iSup_le_eNorm [SecondCountableTopology ι]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [ContinuousENorm E] {p : (ι → Ω → E) → Prop}
    (hX : Locally p ℱ X P) (hp : ∀ Y, p Y → StronglyAdapted ℱ Y) {T : ι}
    (hc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (X · ω) (Set.Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t ≤ T, ‖X t ω‖ₑ) P :=
  MeasureTheory.aemeasurable_iSup_le_eNorm
    (fun t _ ↦ ((hX.aestronglyMeasurable hp t).mono (ℱ.le t)).eNorm) hc

end ProbabilityTheory

namespace ProbabilityTheory.IsLocalizingSequence

open MeasureTheory

/-- A localizing sequence for a filtration also localizes any larger filtration. -/
theorem mono_filtration {ι Ω : Type*} [Preorder ι] [TopologicalSpace ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ 𝒢 : Filtration ι mΩ}
    {τ : ℕ → Ω → WithTop ι} (hτ : IsLocalizingSequence ℱ τ μ) (h : ℱ ≤ 𝒢) :
    IsLocalizingSequence 𝒢 τ μ where
  isStoppingTime n := (hτ.isStoppingTime n).mono_filtration h
  tendsto_top := hτ.tendsto_top
  mono := hτ.mono

end ProbabilityTheory.IsLocalizingSequence

namespace ProbabilityTheory.IsPreLocalizingSequence

open Filter MeasureTheory

/-- The native stopped stages of a pre-localizing sequence converge almost surely at each
fixed time. Eventually both the stopping and the positive-stopping-time indicator disappear. -/
theorem ae_tendsto_stopIndicator {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [Zero E] [TopologicalSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ} {τ : ℕ → Ω → WithTop ι}
    (hτ : IsPreLocalizingSequence ℱ τ P) (X : ι → Ω → E) (t : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ stopIndicator (τ n) X t ω) atTop (𝓝 (X t ω)) :=
  (hτ.ae_eventually_eqOn_stopIndicator (X := X)).mono fun _ hω ↦
    tendsto_const_nhds.congr' ((hω t).mono fun _ hn ↦ (hn Set.self_mem_Iic).symm)

end ProbabilityTheory.IsPreLocalizingSequence

namespace ProbabilityTheory.Locally

open Filter MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [Zero E] [TopologicalSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}
  {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

/-- At each fixed time, the native stopped stages of any local property converge almost surely
to the original process, including the indicator of a strictly positive localizing time. -/
theorem ae_tendsto_stopIndicator_localSeq (hX : Locally p ℱ X P) (t : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ stopIndicator (hX.localSeq n) X t ω) atTop (𝓝 (X t ω)) :=
  hX.isLocalizingSequence_localSeq.toIsPreLocalizingSequence.ae_tendsto_stopIndicator X t

end ProbabilityTheory.Locally

namespace ProbabilityTheory.IsStable

/-- If `p` and `q` are stable, then so is the property of being indistinguishable from the sum of a
process satisfying `p` and a process satisfying `q`. -/
theorem exists_indist_add {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [AddZeroClass E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}
    {p q : (ι → Ω → E) → Prop} (hp : IsStable ℱ p) (hq : IsStable ℱ q) :
    IsStable ℱ fun Y ↦ ∃ M A, p M ∧ q A ∧ Y ≡ᵐ[P] M + A := by
  refine isStable_iff_stopIndicator.2 fun Y ⟨M, A, hM, hA, hY⟩ τ hτ ↦
    ⟨stopIndicator τ M, stopIndicator τ A, isStable_iff_stopIndicator.1 hp _ hM _ hτ,
      isStable_iff_stopIndicator.1 hq _ hA _ hτ, ?_⟩
  rw [← stopIndicator_add]
  exact hY.mono fun ω hω t ↦ stopIndicator_apply_congr rfl fun s _ ↦ hω s

/-- Adding a stable property already satisfied by a process does not change locality. -/
theorem locally_and_iff_of_prop
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [Zero E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}
    {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}
    (hq : IsStable ℱ q) (hqX : q X) :
    Locally (fun Y ↦ p Y ∧ q Y) ℱ X P ↔ Locally p ℱ X P := by
  refine ⟨Locally.left, ?_⟩
  rintro ⟨τ, hτ, hpτ⟩
  exact ⟨τ, hτ, fun n ↦ ⟨hpτ n, hq X hqX (τ n) (hτ.isStoppingTime n)⟩⟩

end ProbabilityTheory.IsStable

/-! ### Localization at a general time index

The primed lemmas below need neither a densely ordered time set nor the absence of a greatest
element, and only an s-finite measure. -/

namespace ProbabilityTheory

open MeasureTheory Filter Set
open scoped ENNReal Topology

section Extraction

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}
  {τ : ℕ → Ω → WithTop ι} {σ : ℕ → ℕ → Ω → WithTop ι}

/-- Diagonal extraction of pre-localizing sequences under a finite measure, given times `T n`
tending to `⊤` such that every time close enough to `⊤` is at least `T n`: there is a strictly
increasing `nk` such that `n ↦ τ n ⊓ σ n (nk n)` is a pre-localizing sequence. -/
private theorem IsPreLocalizingSequence.isPrelocalizingSequence_inf_extraction_of_isFiniteMeasure
    [IsFiniteMeasure P] (hτ : IsPreLocalizingSequence ℱ τ P)
    (hσ : ∀ n, IsPreLocalizingSequence ℱ (σ n) P)
    {T : ℕ → WithTop ι} (hT : Tendsto T atTop (𝓝 ⊤)) (hTle : ∀ n, ∀ᶠ x in 𝓝 ⊤, T n ≤ x) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧
      IsPreLocalizingSequence ℱ (fun i ω ↦ τ i ω ⊓ σ i (nk i) ω) P := by
  -- `G n k` is the event where the `k`-th time of the `n`-th sequence is at least `τ n ⊓ T n`.
  -- We choose `nk n` such that `G n (nk n)` fails with measure at most `2⁻ⁿ`, and conclude with
  -- the Borel–Cantelli lemma.
  let G : ℕ → ℕ → Set Ω := fun n k ↦ {ω | τ n ω ⊓ T n ≤ σ n k ω}
  have hsmall (n : ℕ) : ∀ᶠ k in atTop, P (G n k)ᶜ ≤ (1 / 2) ^ n := by
    have hG (k : ℕ) : MeasurableSet (G n k) :=
      measurableSet_le ((hτ.isStoppingTime n).measurable'.min measurable_const)
        ((hσ n).isStoppingTime k).measurable'
    have hlim := tendsto_measure_compl_of_ae_eventually_mem
      (.of_forall fun k ↦ (hG k).nullMeasurableSet) <| (hσ n).tendsto_top.mono
      fun ω hω ↦ (hω.eventually (hTle n)).mono fun k hk ↦ inf_le_right.trans hk
    exact (hlim.eventually_lt_const (ENNReal.pow_pos (by norm_num) n)).mono fun _ ↦ le_of_lt
  obtain ⟨nk, hnk, hP⟩ := extraction_forall_of_eventually hsmall
  refine ⟨nk, hnk, fun n ↦ (hτ.isStoppingTime n).min ((hσ n).isStoppingTime _), ?_⟩
  have hsum : ∑' n, P (G n (nk n))ᶜ ≠ ∞ :=
    ((tsum_le_tsum hP).trans_lt (tsum_geometric_lt_top.2 (by norm_num))).ne
  filter_upwards [ae_eventually_notMem hsum, hτ.tendsto_top] with ω hω hωτ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hωτ.min hT) tendsto_const_nhds ?_
    (.of_forall fun _ ↦ le_top)
  filter_upwards [hω] with n hn
  exact le_inf inf_le_left (notMem_compl_iff.1 hn)

/-- Diagonal extraction of pre-localizing sequences: for a pre-localizing sequence `τ` and
pre-localizing sequences `σ n`, there is a strictly increasing `nk` such that
`n ↦ τ n ⊓ σ n (nk n)` is a pre-localizing sequence. The time set is any second-countable linear
order and the measure is s-finite. -/
theorem IsPreLocalizingSequence.isPrelocalizingSequence_inf_extraction [SFinite P]
    (hτ : IsPreLocalizingSequence ℱ τ P) (hσ : ∀ n, IsPreLocalizingSequence ℱ (σ n) P) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧
      IsPreLocalizingSequence ℱ (fun i ω ↦ τ i ω ⊓ σ i (nk i) ω) P := by
  -- Pre-localizing sequences only depend on the null sets, which `P.toFinite` shares with `P`.
  obtain ⟨T, hT, hTle⟩ := WithTop.exists_seq_tendsto_top_eventually_le (ι := ι)
  obtain ⟨nk, hnk, h⟩ :=
    (hτ.mono_ac (toFinite_absolutelyContinuous P))
      |>.isPrelocalizingSequence_inf_extraction_of_isFiniteMeasure
      (fun n ↦ (hσ n).mono_ac (toFinite_absolutelyContinuous P)) hT hTle
  exact ⟨nk, hnk, h.mono_ac (absolutelyContinuous_toFinite P)⟩

/-- Diagonal extraction of localizing sequences: for a localizing sequence `τ` and localizing
sequences `σ n`, there is a strictly increasing `nk` such that `n ↦ τ n ⊓ σ n (nk n)` is a
pre-localizing sequence. Unlike Mathlib's
`ProbabilityTheory.IsLocalizingSequence.isPrelocalizingSequence_inf_extraction`, the time set
may have a greatest element and the measure need only be s-finite. This is the case of localizing
sequences of `ProbabilityTheory.IsPreLocalizingSequence.isPrelocalizingSequence_inf_extraction`. -/
theorem IsLocalizingSequence.isPrelocalizingSequence_inf_extraction' [SFinite P]
    (hτ : IsLocalizingSequence ℱ τ P) (hσ : ∀ n, IsLocalizingSequence ℱ (σ n) P) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧
      IsPreLocalizingSequence ℱ (fun i ω ↦ τ i ω ⊓ σ i (nk i) ω) P :=
  hτ.toIsPreLocalizingSequence.isPrelocalizingSequence_inf_extraction
    fun n ↦ (hσ n).toIsPreLocalizingSequence

end Extraction

section SmallMeasure

variable {ι Ω : Type*} [TopologicalSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A lower integral is the supremum of its restrictions to the events that the stopping
times of a pre-localizing sequence reach at least `T`. No measurability of `f` is needed. -/
theorem IsPreLocalizingSequence.lintegral_eq_iSup_setLIntegral [Preorder ι] [OrderTopology ι]
    {ℱ : Filtration ι mΩ} {τ : ℕ → Ω → WithTop ι}
    (hτ : IsPreLocalizingSequence ℱ τ P) (T : ι) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂P = ⨆ n, ∫⁻ ω in {ω | (T : WithTop ι) ≤ τ n ω}, f ω ∂P := by
  -- The stopping times need not be monotone, so take intersections over tails.
  let A (n : ℕ) := {ω | ∀ m ≥ n, (T : WithTop ι) ≤ τ m ω}
  have hA : Monotone A := fun _ _ h _ hω m hm ↦ hω m (h.trans hm)
  have hU : ∀ᵐ ω ∂P, ω ∈ ⋃ n, A n := by
    filter_upwards [hτ.tendsto_top] with ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T)))
    exact Set.mem_iUnion.2 ⟨n, fun m hm ↦ (hn m hm).le⟩
  refine le_antisymm ?_ (iSup_le fun _ ↦ setLIntegral_le_lintegral _ _)
  calc
    _ = ∫⁻ ω in ⋃ n, A n, f ω ∂P := by rw [Measure.restrict_eq_self_of_ae_mem hU]
    _ = _ := setLIntegral_iUnion_of_directed f hA.directed_le
    _ ≤ _ := iSup_mono fun n ↦ lintegral_mono_set (fun _ hω ↦ hω n le_rfl)

/-- Along a pre-localizing sequence `τ` for a finite measure, the measure of the event that `τ n`
is at most a fixed time tends to `0`. -/
theorem IsPreLocalizingSequence.tendsto_measure_le [Preorder ι] [OrderTopology ι]
    [IsFiniteMeasure P] {ℱ : Filtration ι mΩ} {τ : ℕ → Ω → WithTop ι}
    (hτ : IsPreLocalizingSequence ℱ τ P) (T : ι) :
    Tendsto (fun n ↦ P {ω | τ n ω ≤ T}) atTop (𝓝 0) := by
  simpa only [compl_compl] using tendsto_measure_compl_of_ae_eventually_mem
    (G := fun n ↦ {ω | τ n ω ≤ T}ᶜ)
    (.of_forall fun n ↦ (ℱ.le T _ (hτ.isStoppingTime n T)).compl.nullMeasurableSet)
    (hτ.tendsto_top.mono fun ω hω ↦
      (hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ not_le_of_gt hn)

/-- **Pre-localizing sequences from the Borel–Cantelli lemma.** Suppose that the time order has
countable cofinality. If, for every time `T` and every `δ > 0`, there is a stopping time `σ`
satisfying `q` with `P {σ ≤ T} ≤ δ`, then there is a pre-localizing sequence all of whose terms
satisfy `q`. -/
theorem exists_isPreLocalizingSequence_of_forall_exists_measure_le [LinearOrder ι]
    [OrderTopology ι] [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated]
    {ℱ : Filtration ι mΩ} {q : (Ω → WithTop ι) → Prop}
    (h : ∀ T : ι, ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ σ : Ω → WithTop ι, IsStoppingTime ℱ σ ∧ P {ω | σ ω ≤ T} ≤ δ ∧ q σ) :
    ∃ τ : ℕ → Ω → WithTop ι, IsPreLocalizingSequence ℱ τ P ∧ ∀ n, q (τ n) := by
  obtain ⟨T, hT⟩ := exists_seq_tendsto (atTop : Filter ι)
  obtain ⟨δ, hδ, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  choose τ hτ hτP hτq using fun k ↦ h (T k) (δ k) (hδ k)
  refine ⟨τ, ⟨hτ, ?_⟩, hτq⟩
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le
    (hδ_sum.trans ENNReal.one_lt_top) (.of_forall hτP)] with ω hω
  refine (WithTop.tendsto_nhds_top_iff _).2 fun i ↦ ?_
  filter_upwards [hω, tendsto_atTop.1 hT i] with k hk hik
  exact (WithTop.coe_le_coe.2 hik).trans_lt (not_le.1 hk)

end SmallMeasure

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}
  {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

/-- On a right-continuous filtration, the nondecreasing lower envelope
`i ↦ ⨅ j ≥ i, τ j` of a pre-localizing sequence is a localizing sequence. Unlike Mathlib's
`ProbabilityTheory.IsPreLocalizingSequence.isLocalizingSequence_biInf`, the time set need not be
densely ordered nor without a greatest element. -/
theorem IsPreLocalizingSequence.isLocalizingSequence_biInf' [FirstCountableTopology ι]
    [ℱ.IsRightContinuous] {τ : ℕ → Ω → WithTop ι} (hτ : IsPreLocalizingSequence ℱ τ P) :
    IsLocalizingSequence ℱ (fun i ω ↦ ⨅ j ≥ i, τ j ω) P where
  isStoppingTime n := IsStoppingTime.biInf' (to_countable {j | j ≥ n})
    fun j _ ↦ hτ.isStoppingTime j
  mono := ae_of_all _ fun _ n m hnm ↦
    iInf_le_iInf_of_subset (s := {j | j ≥ m}) (t := {j | j ≥ n}) fun _ hk ↦ hnm.trans hk
  tendsto_top := by
    filter_upwards [hτ.tendsto_top] with ω hω
    rw [← hω.liminf_eq, liminf_eq_iSup_iInf_of_nat]
    exact tendsto_atTop_iSup fun n m hnm ↦
      iInf_le_iInf_of_subset (s := {j | j ≥ m}) (t := {j | j ≥ n}) fun _ hk ↦ hnm.trans hk

/-- On a right-continuous filtration, if a stable property holds for every `stopIndicator (τ n) X`
along a pre-localizing sequence `τ`, then it holds for every `stopIndicator (σ n) X` along a
localizing sequence `σ` which is nondecreasing at every sample point, not only almost surely. -/
theorem IsStable.exists_monotone_of_isPreLocalizingSequence [Zero E] [FirstCountableTopology ι]
    [ℱ.IsRightContinuous] {τ : ℕ → Ω → WithTop ι} (hp : IsStable ℱ p)
    (hτ : IsPreLocalizingSequence ℱ τ P) (hpτ : ∀ n, p (stopIndicator (τ n) X)) :
    ∃ σ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ σ P ∧ (∀ ω, Monotone (σ · ω)) ∧
      ∀ n, p (stopIndicator (σ n) X) := by
  have hσ := hτ.isLocalizingSequence_biInf'
  refine ⟨_, hσ, fun ω n m hnm ↦ biInf_mono fun j hj ↦ hnm.trans hj, fun n ↦ ?_⟩
  -- The envelope at `n` is below `τ n`, so stopping at `τ n` first changes nothing.
  have hle : (fun ω ↦ ⨅ j ≥ n, τ j ω) ≤ τ n := fun ω ↦ iInf₂_le n le_rfl
  rw [← inf_eq_left.mpr hle, ← stopIndicator_stopIndicator]
  exact isStable_iff_stopIndicator.mp hp _ (hpτ n) _ (hσ.isStoppingTime n)

/-- On a right-continuous filtration, a stable property which holds locally holds along a localizing
sequence which is nondecreasing at every sample point, not only almost surely. -/
theorem IsStable.exists_monotone_localSeq [Zero E] [FirstCountableTopology ι]
    [ℱ.IsRightContinuous] (hp : IsStable ℱ p) (hX : Locally p ℱ X P) :
    ∃ τ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ τ P ∧ (∀ ω, Monotone (τ · ω)) ∧
      ∀ n, p (stopIndicator (τ n) X) :=
  hp.exists_monotone_of_isPreLocalizingSequence
    hX.isLocalizingSequence_localSeq.toIsPreLocalizingSequence hX.stopIndicator_localSeq

/-- On a right-continuous filtration, a process `X` satisfies a stable property `p` locally as soon
as there is a pre-localizing sequence `τ` such that, for all `n`, the process
`fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)` stopped at `τ n` satisfies `p`. Unlike Mathlib's
`ProbabilityTheory.IsStable.locally_of_isPreLocalizingSequence`, the time set need not be
densely ordered nor without a greatest element. -/
theorem IsStable.locally_of_isPreLocalizingSequence' [Zero E] [FirstCountableTopology ι]
    [ℱ.IsRightContinuous] {τ : ℕ → Ω → WithTop ι} (hp : IsStable ℱ p)
    (hτ : IsPreLocalizingSequence ℱ τ P)
    (hpτ : ∀ n, p (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n))) :
    Locally p ℱ X P := by
  obtain ⟨σ, hσ, -, hpσ⟩ := hp.exists_monotone_of_isPreLocalizingSequence hτ
    fun n ↦ (stopIndicator_def (τ n) X).symm ▸ hpτ n
  exact locally_iff_stopIndicator.mpr ⟨σ, hσ, hpσ⟩

/-- On a right-continuous filtration indexed by a time order with countable cofinality, a process
`X` satisfies a stable property `p` locally as soon as, for every time `T` and every `δ > 0`, there
is a stopping time `σ` with `P {σ ≤ T} ≤ δ` such that `1_{σ > ⊥} X^σ` satisfies `p`. -/
theorem IsStable.locally_of_forall_exists_measure_le [Zero E] [FirstCountableTopology ι]
    [(atTop : Filter ι).IsCountablyGenerated] [ℱ.IsRightContinuous] (hp : IsStable ℱ p)
    (h : ∀ T : ι, ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ σ : Ω → WithTop ι, IsStoppingTime ℱ σ ∧ P {ω | σ ω ≤ T} ≤ δ ∧ p (stopIndicator σ X)) :
    Locally p ℱ X P := by
  obtain ⟨τ, hτ, hτp⟩ := exists_isPreLocalizingSequence_of_forall_exists_measure_le h
  exact hp.locally_of_isPreLocalizingSequence' hτ fun n ↦ stopIndicator_def (τ n) X ▸ hτp n

/-- On a right-continuous filtration indexed by a time order with countable cofinality, and for a
finite measure, a process `X` satisfies a stable property `p` locally if and only if, for every time
`T` and every `δ > 0`, there is a stopping time `σ` with `P {σ ≤ T} ≤ δ` such that `1_{σ > ⊥} X^σ`
satisfies `p`. -/
theorem IsStable.locally_iff_forall_exists_measure_le [Zero E] [FirstCountableTopology ι]
    [(atTop : Filter ι).IsCountablyGenerated] [ℱ.IsRightContinuous] [IsFiniteMeasure P]
    (hp : IsStable ℱ p) :
    Locally p ℱ X P ↔ ∀ T : ι, ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ σ : Ω → WithTop ι, IsStoppingTime ℱ σ ∧ P {ω | σ ω ≤ T} ≤ δ ∧ p (stopIndicator σ X) := by
  refine ⟨fun h T δ hδ ↦ ?_, hp.locally_of_forall_exists_measure_le⟩
  obtain ⟨τ, hτ, hτp⟩ := locally_iff_stopIndicator.1 h
  obtain ⟨n, hn⟩ := ((hτ.tendsto_measure_le T).eventually (ge_mem_nhds hδ)).exists
  exact ⟨τ n, hτ.isStoppingTime n, hn, hτp n⟩

section Induction

variable [SecondCountableTopology ι] [SFinite P] [Zero E] [ℱ.IsRightContinuous]

/-- On a right-continuous filtration, localizing a stable property twice is the same as
localizing it once. Unlike Mathlib's `ProbabilityTheory.IsStable.locally_locally_iff`, the time
set need not be densely ordered nor without a greatest element, and the measure need only be
s-finite. -/
@[simp]
theorem IsStable.locally_locally_iff' (hp : IsStable ℱ p) :
    Locally (fun Y ↦ Locally p ℱ Y P) ℱ X P ↔ Locally p ℱ X P := by
  refine ⟨fun hL ↦ ?_, fun hL ↦ .of_prop hL⟩
  choose τ hτ₁ hτ₂ using hL.stoppedProcess_localSeq
  obtain ⟨nk, -, hpre⟩ :=
    hL.isLocalizingSequence_localSeq.isPrelocalizingSequence_inf_extraction' hτ₁
  refine hp.locally_of_isPreLocalizingSequence' hpre fun n ↦ ?_
  convert hτ₂ n (nk n) using 1
  ext i ω
  rw [stoppedProcess_indicator_comm', stoppedProcess_indicator_comm',
    stoppedProcess_stoppedProcess, stoppedProcess_indicator_comm']
  simp only [lt_inf_iff, indicator_indicator]
  congr 1
  · ext; grind
  · rw [inf_comm, Pi.inf_def]

/-- On a right-continuous filtration, if `q` is stable and `p` implies `q` locally, then `p`
locally implies `q` locally. This is the general-index form of Mathlib's
`ProbabilityTheory.IsStable.locally_induction`. -/
theorem IsStable.locally_induction' (hq : IsStable ℱ q) (hpq : ∀ Y, p Y → Locally q ℱ Y P)
    (hpX : Locally p ℱ X P) : Locally q ℱ X P :=
  hq.locally_locally_iff'.1 <| hpX.mono hpq

/-- On a right-continuous filtration, if `p`, `q` and `r` are stable and `r` and `p` together
imply `q` locally, then `r` locally and `p` locally imply `q` locally. This is the general-index
form of Mathlib's `ProbabilityTheory.IsStable.locally_induction₂`. -/
theorem IsStable.locally_induction₂' {r : (ι → Ω → E) → Prop}
    (hrpq : ∀ Y, r Y → p Y → Locally q ℱ Y P) (hr : IsStable ℱ r) (hp : IsStable ℱ p)
    (hq : IsStable ℱ q) (hrX : Locally r ℱ X P) (hpX : Locally p ℱ X P) :
    Locally q ℱ X P :=
  hq.locally_induction' (p := fun Y ↦ r Y ∧ p Y) (and_imp.2 <| hrpq ·) <|
    (hr.locally_and_iff hp).2 ⟨hrX, hpX⟩

end Induction

end ProbabilityTheory

namespace MeasureTheory.Filtration

open ProbabilityTheory

/-- Strong progressivity is stable under native indicator-stopping. -/
theorem isStable_isStronglyProgressive
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [PseudoMetrizableSpace ι] [MeasurableSpace ι] [BorelSpace ι]
    {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [Zero E]
    (ℱ : Filtration ι mΩ) : IsStable ℱ (IsStronglyProgressive (β := E) ℱ) := by
  intro X hp τ hτ
  rw [stoppedProcess_indicator_comm']
  exact (hp.stoppedProcess hτ).indicator (fun t ↦ ℱ.mono bot_le _ (hτ.measurableSet_gt ⊥))

/-- Joint strong measurability is stable under native indicator-stopping. -/
theorem isStable_stronglyMeasurable_uncurry
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [BorelSpace ι]
    {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [Zero E] (ℱ : Filtration ι mΩ) :
    IsStable ℱ (fun X : ι → Ω → E ↦ StronglyMeasurable (Function.uncurry X)) := by
  intro X hX τ hτ
  refine StronglyMeasurable.uncurry_stoppedProcess ?_ hτ.measurable'
  rw [Set.uncurry_indicator]
  exact hX.indicator (measurable_snd (ℱ.le ⊥ _ (hτ.measurableSet_gt ⊥)))

/-- Almost-sure path continuity is stable under native indicator-stopping. -/
theorem isStable_ae_continuous
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι]
    {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [Zero E]
    (ℱ : Filtration ι mΩ) (P : Measure Ω) :
    IsStable ℱ (fun X : ι → Ω → E ↦ ∀ᵐ ω ∂P, Continuous (X · ω)) :=
  isStable_ae_path continuous_const fun _ _ _ hf ↦ hf.comp (continuous_id.min continuous_const)

/-- Almost-sure path right continuity is stable under native indicator-stopping. -/
theorem isStable_ae_isRightContinuous
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι]
    {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [Zero E]
    (ℱ : Filtration ι mΩ) (P : Measure Ω) :
    IsStable ℱ (fun X : ι → Ω → E ↦ ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) :=
  isStable_iff_stopIndicator.2 fun _ hX _ _ ↦ hX.mono fun _ hω ↦ hω.stopIndicator

end MeasureTheory.Filtration

namespace MeasureTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

/-- If `X` is strongly adapted with right-continuous paths, then `stopIndicator τ X` is strongly
adapted, for every stopping time `τ`. -/
protected theorem StronglyAdapted.stopIndicator {E : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] [Zero E] {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X)
    (hX_rc : ∀ ω, _root_.IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 (stopIndicator τ X) := by
  borelize ι
  exact (ProbabilityTheory.isStable_iff_stopIndicator.1 𝓕.isStable_isStronglyProgressive X
    (hX.isStronglyProgressive_of_isRightContinuous hX_rc) τ hτ).stronglyAdapted

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- If `X` is strongly adapted, then `stopIndicator τ X` is strongly adapted, for every stopping
time `τ` with countable range. No regularity of the paths is needed. -/
theorem StronglyAdapted.stopIndicator_of_countable_range {E : Type*} [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X) (hτ : IsStoppingTime 𝓕 τ)
    (hc : (Set.range τ).Countable) : StronglyAdapted 𝓕 (stopIndicator τ X) := fun t ↦ by
  rw [stopIndicator_eq_indicator]
  exact (hX.stoppedProcess_of_countable_range hτ hc t).indicator
    (𝓕.mono bot_le _ (hτ.measurableSet_gt ⊥))

/-- If `X` has strongly measurable values and right-continuous paths, then `stopIndicator τ X` has
strongly measurable values, for every stopping time `τ`. The process need not be adapted. -/
theorem stronglyMeasurable_stopIndicator {E : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] [Zero E] {X : ι → Ω → E} (hX : ∀ t, StronglyMeasurable (X t))
    (hX_rc : ∀ ω, _root_.IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    StronglyMeasurable (stopIndicator τ X t) := by
  -- Every σ-algebra of the filtration `⊤` is `mΩ`, so `X` is adapted to it.
  have h_top (s : ι) : mΩ ≤ (⊤ : Filtration ι mΩ) s := le_rfl
  have hX_top : StronglyAdapted (⊤ : Filtration ι mΩ) X := fun s ↦ (hX s).mono (h_top s)
  have hτ_top : IsStoppingTime (⊤ : Filtration ι mΩ) τ := fun s ↦ h_top s _ (𝓕.le s _ (hτ s))
  exact (hX_top.stopIndicator hX_rc hτ_top t).mono (Filtration.le _ t)

/-- If `X` has almost everywhere strongly measurable values and almost surely right-continuous
paths, then `stopIndicator τ X` has almost everywhere strongly measurable values, for every stopping
time `τ`. The process need not be adapted. -/
theorem aestronglyMeasurable_stopIndicator {E : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] [Zero E] {P : Measure Ω} {X : ι → Ω → E}
    (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    AEStronglyMeasurable (stopIndicator τ X t) P := by
  -- Every time is a limit from the right, in the wide sense, of times in the countable set `D`.
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (Set.univ : Set ι)
  -- Replace by `0` the paths outside a measurable event `S` of full measure.
  obtain ⟨S, hS, hS_meas, hS_prop⟩ :=
    (hX_rc.and ((ae_ball_iff hDc).2 fun s _ ↦ (hX s).ae_eq_mk)).exists_measurable_mem
  let Y : ι → Ω → E := fun s ↦ S.indicator (X s)
  have hY_rc (ω : Ω) : _root_.IsRightContinuous (Y · ω) := by
    by_cases hω : ω ∈ S
    · simpa [Y, hω] using (hS_prop ω hω).1
    · simp [Y, hω, continuous_const.isRightContinuous]
  have hY (s : ι) : StronglyMeasurable (Y s) := by
    obtain ⟨u, hu, hu_lim⟩ := mem_closure_iff_seq_limit.1 (hD s (Set.mem_univ s))
    refine stronglyMeasurable_of_tendsto atTop (f := fun n ↦ Y (u n)) (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    · have h_eq : Y (u n) = S.indicator ((hX (u n)).mk (X (u n))) :=
        Set.indicator_congr fun ω hω ↦ (hS_prop ω hω).2 _ (hu n).1
      exact h_eq ▸ (hX (u n)).stronglyMeasurable_mk.indicator hS_meas
    · exact (continuousWithinAt_Ioi_iff_Ici.1 (hY_rc ω s)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hu_lim, .of_forall fun n ↦ (hu n).2⟩)
  refine ⟨_, stronglyMeasurable_stopIndicator hY hY_rc hτ t, ?_⟩
  filter_upwards [hS] with ω hω
  exact stopIndicator_apply_congr rfl fun s _ ↦ (Set.indicator_of_mem hω (X s)).symm

/-- Stopping an adapted process with nondecreasing right-continuous paths which is integrable at
every time gives a process which is integrable at every time. -/
theorem StronglyAdapted.integrable_stopIndicator_of_monotone {P : Measure Ω} {A : ι → Ω → ℝ}
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, _root_.IsRightContinuous (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    Integrable (stopIndicator τ A t) P := by
  borelize ι
  have hm := ((hA.isStronglyProgressive_of_isRightContinuous hA_rc).stoppedProcess
    hτ).stronglyAdapted t
  rw [stopIndicator_eq_indicator]
  refine (integrable_of_le_of_le (hm.mono (𝓕.le t)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_) (hA_int ⊥) (hA_int t)).indicator
    (𝓕.le _ _ (hτ.measurableSet_gt ⊥))
  · simpa using (hA_mono ω).stoppedProcess (τ := τ) (bot_le (a := t))
  · exact hA_mono ω (WithTop.untopA_le (min_le_left _ _))

/-- The adapted processes with nondecreasing right-continuous paths which are integrable at every
time form a stable class. -/
theorem Filtration.isStable_stronglyAdapted_monotone_isRightContinuous_integrable
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    ProbabilityTheory.IsStable 𝓕 fun A : ι → Ω → ℝ ↦ StronglyAdapted 𝓕 A ∧
      (∀ ω, Monotone (A · ω)) ∧ (∀ ω, _root_.IsRightContinuous (A · ω)) ∧
        ∀ t, Integrable (A t) P :=
  ProbabilityTheory.isStable_iff_stopIndicator.2 fun _ ⟨hA, hA_mono, hA_rc, hA_int⟩ _ hτ ↦
    ⟨hA.stopIndicator hA_rc hτ, fun ω ↦ (hA_mono ω).stopIndicator,
      fun ω ↦ (hA_rc ω).stopIndicator,
      hA.integrable_stopIndicator_of_monotone hA_mono hA_rc hA_int hτ⟩

end MeasureTheory

namespace MeasureTheory.IsStronglyProgressive

open ProbabilityTheory

/-- For a strongly progressive process with almost-surely continuous paths, localizing a property
is equivalent to localizing it together with strong progressivity and almost-sure continuity. -/
theorem locally_iff_locally_isStronglyProgressive_ae_continuous
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [PseudoMetrizableSpace ι] [MeasurableSpace ι] [BorelSpace ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace E] [Zero E]
    {ℱ : Filtration ι mΩ} {X : ι → Ω → E}
    (hp : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (p : (ι → Ω → E) → Prop) :
    Locally p ℱ X P ↔ Locally (fun Y ↦ p Y ∧ IsStronglyProgressive ℱ Y ∧
      ∀ᵐ ω ∂P, Continuous (Y · ω)) ℱ X P := by
  exact ((ℱ.isStable_isStronglyProgressive.and (ℱ.isStable_ae_continuous P)).locally_and_iff_of_prop
    ⟨hp, hc⟩).symm

/-- For a strongly progressive process with almost-surely right-continuous paths, localizing a
property is equivalent to localizing it together with both regularity requirements. -/
theorem locally_iff_locally_isStronglyProgressive_ae_isRightContinuous
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [PseudoMetrizableSpace ι] [MeasurableSpace ι] [BorelSpace ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace E] [Zero E]
    {ℱ : Filtration ι mΩ} {X : ι → Ω → E}
    (hp : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (p : (ι → Ω → E) → Prop) :
    Locally p ℱ X P ↔ Locally (fun Y ↦ p Y ∧ IsStronglyProgressive ℱ Y ∧
      ∀ᵐ ω ∂P, IsRightContinuous (Y · ω)) ℱ X P := by
  exact ((ℱ.isStable_isStronglyProgressive.and
    (ℱ.isStable_ae_isRightContinuous P)).locally_and_iff_of_prop ⟨hp, hc⟩).symm

end MeasureTheory.IsStronglyProgressive
