/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Indistinguishability of continuous and right-continuous stochastic processes

Two stochastic processes on a separable topological index space taking values in a Hausdorff space
that are modifications of each other and have almost surely continuous sample paths are
indistinguishable. Neither finiteness of the measure nor measurability of the processes is needed.
The same holds for almost surely right-continuous paths on a second-countable linear order, which
may have gaps. Indistinguishable processes agree almost everywhere as functions of time and outcome,
for any measure on the time axis. A process whose paths almost surely have a given property, such as
continuity, is indistinguishable from a process all of whose paths have it.

## Main results

* `TauCeti.indist_of_ae_continuous`: almost surely continuous modifications on a separable index
  space into a `T₂` space are indistinguishable.
* `TauCeti.indist_of_ae_isRightContinuous`: almost surely right-continuous modifications on a
  second-countable linear order into a `T₂` space are indistinguishable.
* `ProbabilityTheory.indist_iff_measure_snd_image_eq_zero`: two processes are indistinguishable if
  and only if the projection on the sample space of the set where they differ is a null set.
* `ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod`: indistinguishable processes agree
  `(μ × P)`-almost everywhere.
* `TauCeti.exists_indist_forall_of_ae`: a process whose paths almost surely satisfy a property which
  is satisfied by some path is indistinguishable from a process all of whose paths satisfy it.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti

/-- Two modifications on a separable index space with almost surely continuous paths into a `T₂`
space are indistinguishable. Neither finiteness of `P` nor measurability of the processes is
needed. -/
theorem indist_of_ae_continuous {ι Ω E : Type*} [TopologicalSpace ι] [SeparableSpace ι]
    [TopologicalSpace E] [T2Space E] {_ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : ι → Ω → E} (hX : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hY : ∀ᵐ ω ∂P, Continuous (Y · ω)) (hXY : ∀ t, X t =ᵐ[P] Y t) :
    X ≡ᵐ[P] Y := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense ι
  have hD : ∀ᵐ ω ∂P, ∀ t ∈ D, X t ω = Y t ω := (ae_ball_iff hDc).2 fun t _ ↦ hXY t
  filter_upwards [hX, hY, hD] with ω hXω hYω hDω
  exact fun t ↦ congr_fun (Continuous.ext_on hDd hXω hYω hDω) t

/-- Two modifications with almost surely right-continuous paths into a `T₂` space, on a linear order
with a second-countable order topology, are indistinguishable. The index may have gaps or a last
element, and neither finiteness of `P` nor measurability of the processes is needed. -/
theorem indist_of_ae_isRightContinuous {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace E] [T2Space E]
    {_ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hY : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
    (hXY : ∀ t, X t =ᵐ[P] Y t) : X ≡ᵐ[P] Y := by
  -- Every time is a limit from the right, in the wide sense, of times in the countable set `D`.
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set ι)
  filter_upwards [hX, hY, (ae_ball_iff hDc).2 fun t _ ↦ hXY t] with ω hXω hYω hDω t
  have : (𝓝[D ∩ Ici t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD t (mem_univ t))
  have hsub : D ∩ Ici t ⊆ Ici t := inter_subset_right
  refine tendsto_nhds_unique_of_eventuallyEq
    ((continuousWithinAt_Ioi_iff_Ici.1 (hXω t)).mono hsub)
    ((continuousWithinAt_Ioi_iff_Ici.1 (hYω t)).mono hsub) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using hDω u hu.1

/-- If some path satisfies `p`, for instance a constant path when `p` is the continuity, then a
process whose paths almost surely satisfy `p` is indistinguishable from a process all of whose
paths satisfy `p`. -/
theorem exists_indist_forall_of_ae {ι Ω E : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {p : (ι → E) → Prop} (hp : ∃ f, p f) {X : ι → Ω → E} (hX : ∀ᵐ ω ∂P, p (X · ω)) :
    ∃ Y : ι → Ω → E, X ≡ᵐ[P] Y ∧ ∀ ω, p (Y · ω) := by
  classical
  obtain ⟨f, hf⟩ := hp
  refine ⟨fun t ω ↦ if p (X · ω) then X t ω else f t, ?_, fun ω ↦ ?_⟩
  · filter_upwards [hX] with ω hω t
    simp only [hω, ite_true]
  · by_cases hω : p (X · ω)
    · simp only [hω, ite_true]
    · simpa only [hω, ite_false] using hf

end TauCeti

/-- Two processes are indistinguishable if and only if the set of times and outcomes at which they
differ is evanescent: its projection on the sample space is a null set. -/
theorem ProbabilityTheory.indist_iff_measure_snd_image_eq_zero {ι Ω E : Type*}
    {_ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E} :
    X ≡ᵐ[P] Y ↔ P (Prod.snd '' {p : ι × Ω | X p.1 p.2 ≠ Y p.1 p.2}) = 0 := by
  have heq : Prod.snd '' {p : ι × Ω | X p.1 p.2 ≠ Y p.1 p.2} = {ω | ¬ ∀ t, X t ω = Y t ω} := by
    ext ω
    simp
  rw [heq]
  exact ae_iff

/-- Indistinguishable processes agree almost everywhere as functions of time and outcome, for any
measure on the time axis. -/
theorem ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod {ι Ω E : Type*}
    [MeasurableSpace ι] {_ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}
    (h : X ≡ᵐ[P] Y) (μ : Measure ι) :
    Function.uncurry X =ᵐ[μ.prod P] Function.uncurry Y :=
  (Measure.quasiMeasurePreserving_snd.ae h).mono fun p hp ↦ hp p.1
