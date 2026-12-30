/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Progressive
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Version
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# The exit of a continuous process from a Borel set

Let `X` be a process with almost surely continuous paths and `D` a Borel set in its state space.
For every s-finite measure on the probability space, the event that `X` stays in `D` during a Borel
set of times is null-measurable, and the position of `X` at the first entrance time into a Borel set
is almost everywhere measurable. Neither needs a filtration. The proofs use the measurable
projection theorem. On a path that never enters the set, the position in question is the one at an
arbitrary fixed time, the value that `MeasureTheory.stoppedValue` has at an infinite time.

The first exit time from `D` after the time `a` is the first entrance time
`Function.hittingAfter (X · ω) Dᶜ a` into the complement. The position at a finite first exit time
is on the frontier of `D` if time is densely ordered and the path is continuous and starts in the
closure of `D` (`Continuous.stoppedValue_hittingAfter_compl_mem_frontier`).

On a finite measure space the measure of the event of staying in `D` during `[s, t]` tends to zero
as `s` tends to `a` from the right, if the process is outside `D` at times after `a` that are
arbitrarily close to `a`. The measure of the event of leaving an open set `D` during `[a, t]` tends
to zero as `t` tends to `a` from the right, if the process is in `D` at time `a`.

## Main results

* `MeasurableSet.nullMeasurableSet_forall_mem`: the event that a process with almost surely
  continuous paths stays in a Borel set during a Borel set of times is null-measurable.
* `MeasurableSet.aemeasurable_stoppedValue_hittingAfter`: the position of such a process at its
  first entrance time into a Borel set is almost everywhere measurable.
* `MeasurableSet.tendsto_measure_forall_mem_Icc`: on a finite measure space, if a process with
  almost surely continuous paths is almost surely outside a Borel set at times `u > a` arbitrarily
  close to `a`, the measure of the event that it stays in this set during `[s, t]` tends to zero as
  `s` tends to `a` from the right, for `t > a`.
* `IsOpen.tendsto_measure_compl_forall_mem_Icc`: on a finite measure space, if a process with
  almost surely continuous paths is almost surely in an open set at time `a`, the measure of the
  event that it leaves this set during `[a, t]` tends to zero as `t` tends to `a` from the right.

## References

* C. Dellacherie, P.-A. Meyer, *Probabilities and Potential*, North-Holland, 1978, Chapter III, §§13
  and 44.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

variable {ι Ω E : Type*} [TopologicalSpace ι] [TopologicalSpace E] [PseudoMetrizableSpace E]
  {_ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {D : Set E}

namespace MeasurableSet

variable [MeasurableSpace E] [BorelSpace E]

/-- The event that a process with almost surely continuous paths stays in a Borel set `D` during a
Borel set `T` of times is null-measurable for every s-finite measure. -/
theorem nullMeasurableSet_forall_mem [MetrizableSpace ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι] [SFinite P]
    (hD : MeasurableSet D) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) {T : Set ι} (hT : MeasurableSet T) :
    NullMeasurableSet {ω | ∀ u ∈ T, X u ω ∈ D} P := by
  obtain ⟨Y, hYm, hYc, hYX⟩ := TauCeti.Probability.exists_stronglyMeasurable_continuous_indist hX hc
  have hY : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc fun t ↦ (hYm t).measurable
  have hA : MeasurableSet {p : ι × Ω | p.1 ∈ T ∧ Y p.1 p.2 ∉ D} :=
    (measurable_fst hT).inter (hY hD.compl)
  refine (hA.nullMeasurableSet_image_snd (μ := P)).compl.congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hYX] with ω hω
  simp [hω]

/-- The position of a process with almost surely continuous paths at its first entrance time into a
Borel set is almost everywhere measurable for every s-finite measure. On paths that never enter the
set the position is taken at an arbitrary fixed time. -/
theorem aemeasurable_stoppedValue_hittingAfter [ConditionallyCompleteLinearOrder ι] [Nonempty ι]
    [OrderTopology ι] [SecondCountableTopology ι] [SFinite P] (hD : MeasurableSet D)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (a : ι) :
    AEMeasurable (stoppedValue X fun ω ↦ Function.hittingAfter (X · ω) D a) P := by
  borelize ι
  have := TauCeti.polishSpace_of_compactIccSpace ι
  obtain ⟨Y, hYm, hYc, hYX⟩ := TauCeti.Probability.exists_stronglyMeasurable_continuous_indist hX hc
  have hτ := aemeasurable_hittingAfter
    (measurable_uncurry_of_continuous_of_measurable hYc fun t ↦ (hYm t).measurable) hD P a
  refine (stronglyMeasurable_stoppedValue_of_continuous hYm hYc
    hτ.measurable_mk).measurable.aemeasurable.congr ?_
  filter_upwards [hYX, hτ.ae_eq_mk] with ω h hω
  simp only [stoppedValue, h, ← hω]

end MeasurableSet

variable [LinearOrder ι] [OrderTopology ι] [PolishSpace ι] [IsFiniteMeasure P]

/-- Let `X` be a process on a finite measure space with almost surely continuous paths, `D` a Borel
set and `a < t`. If almost surely `X` is outside `D` at times `u > a` arbitrarily close to `a`, then
the measure of the event that `X` stays in `D` during `[s, t]` tends to zero as `s > a` tends to
`a`. -/
theorem MeasurableSet.tendsto_measure_forall_mem_Icc [MeasurableSpace E] [BorelSpace E]
    (hD : MeasurableSet D) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) {a t : ι} (hx : ∀ᵐ ω ∂P, ∃ᶠ u in 𝓝[>] a, X u ω ∉ D)
    (ht : a < t) :
    Tendsto (fun s ↦ P {ω | ∀ u ∈ Icc s t, X u ω ∈ D}) (𝓝[>] a) (𝓝 0) := by
  borelize ι
  have h := tendsto_measure_biInter_gt (μ := P) (a := a)
    (s := fun s ↦ {ω | ∀ u ∈ Icc s t, X u ω ∈ D})
    (fun s _ ↦ hD.nullMeasurableSet_forall_mem hX hc measurableSet_Icc)
    (fun r s _ hrs ω h u hu ↦ h u ⟨hrs.trans hu.1, hu.2⟩) ⟨t, ht, measure_ne_top P _⟩
  rwa [measure_eq_zero_iff_ae_notMem.2 (hx.mono fun ω h hω ↦ ?_)] at h
  obtain ⟨r, hr, hra, hrt⟩ := (h.and_eventually (Ioc_mem_nhdsGT ht)).exists
  exact hr (mem_iInter₂.1 hω r hra r ⟨le_rfl, hrt⟩)

/-- Let `X` be a process on a finite measure space with almost surely continuous paths that is in
the open set `D` at time `a` almost surely. Then the measure of the event that `X` is outside `D` at
some time in `[a, t]` tends to zero as `t > a` tends to `a`. -/
theorem IsOpen.tendsto_measure_compl_forall_mem_Icc (hD : IsOpen D)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) {a : ι}
    (ha : ∀ᵐ ω ∂P, X a ω ∈ D) :
    Tendsto (fun t ↦ P {ω | ∀ u ∈ Icc a t, X u ω ∈ D}ᶜ) (𝓝[>] a) (𝓝 0) := by
  borelize E ι
  rcases eq_or_neBot (𝓝[>] a) with hbot | _
  · simp [hbot]
  obtain ⟨b, hb⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : Ioi a ∈ 𝓝[>] a)
  have h := tendsto_measure_biInter_gt (μ := P) (a := a)
    (s := fun t ↦ {ω | ∀ u ∈ Icc a t, X u ω ∈ D}ᶜ)
    (fun t _ ↦ (hD.measurableSet.nullMeasurableSet_forall_mem hX hc measurableSet_Icc).compl)
    (fun r s _ hrs ↦ compl_subset_compl.2 fun ω h u hu ↦ h u ⟨hu.1, hu.2.trans hrs⟩)
    ⟨b, hb, measure_ne_top P _⟩
  rwa [measure_eq_zero_iff_ae_notMem.2 ?_] at h
  filter_upwards [hc, ha] with ω hω ha h
  obtain ⟨c, hac, hcD⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hb).1
    (mem_nhdsWithin_of_mem_nhds (hω.continuousAt (hD.mem_nhds ha)))
  obtain ⟨r, har, hrc⟩ := Filter.nonempty_of_mem (Ioo_mem_nhdsGT hac)
  exact mem_iInter₂.1 h r har fun u hu ↦ hcD ⟨hu.1, hu.2.trans_lt hrc⟩
