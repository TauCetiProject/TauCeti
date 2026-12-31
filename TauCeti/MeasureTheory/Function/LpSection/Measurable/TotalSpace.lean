/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# Measurable sections as maps into the total space

A section `s` of a vector bundle `E → B` is measurable in the sense of
`TauCeti.AEStronglyMeasurableSection` when its coordinates in the bundle charts are measurable. It
is also the map `x ↦ ⟨x, s x⟩` from the base to the total space, and one can ask that this map be
a.e.-strongly measurable. This file proves that the two notions agree over a second-countable base,
if the total space is pseudometrizable
(`TauCeti.aestronglyMeasurableSection_iff_aestronglyMeasurable_totalSpaceMk`).

The second notion mentions no chart and no choice of a chart at each point, so it is the one in
which measurability of sections is usually stated; the first is the one that is convenient in
proofs. The implication from the first to the second needs only that the base is pseudometrizable
(`TauCeti.AEStronglyMeasurableSection.aestronglyMeasurable_totalSpaceMk`).
-/

public section

open Bundle MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] {μ : Measure B} {s : ∀ x, E x}

/-- A section is a.e.-strongly measurable if it is so as a map into the total space, when the total
space is pseudometrizable. -/
theorem AEStronglyMeasurableSection.of_aestronglyMeasurable_totalSpaceMk
    [PseudoMetrizableSpace (TotalSpace F E)]
    (hs : AEStronglyMeasurable (fun x ↦ TotalSpace.mk' F x (s x)) μ) :
    AEStronglyMeasurableSection 𝕜 F μ s :=
  .of_coord fun e _ ↦ (continuous_snd.comp_continuousOn e.continuousOn).comp_aestronglyMeasurable
    hs.restrict ((ae_restrict_mem e.open_baseSet.measurableSet).mono fun _ hx ↦ e.mem_source.2 hx)

variable [SecondCountableTopology B]

/-- An a.e.-strongly measurable section is a.e.-strongly measurable as a map into the total space,
over a second-countable pseudometrizable base. -/
theorem AEStronglyMeasurableSection.aestronglyMeasurable_totalSpaceMk [PseudoMetrizableSpace B]
    (hs : AEStronglyMeasurableSection 𝕜 F μ s) :
    AEStronglyMeasurable (fun x ↦ TotalSpace.mk' F x (s x)) μ := by
  cases isEmpty_or_nonempty B
  · exact .of_subsingleton_dom
  obtain ⟨p, hp⟩ := FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ (F := F) (V := E)
  rw [← Measure.restrict_univ (μ := μ), ← hp, aestronglyMeasurable_iUnion_iff]
  intro n
  -- On the domain of a chart `e`, the section is the inverse of `e` applied to its coordinates.
  set e := trivializationAt F E (p n)
  have hmem := ae_restrict_mem (μ := μ) e.open_baseSet.measurableSet
  refine (e.continuousOn_invFun.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk (hs.aestronglyMeasurable_coord e))
    (hmem.mono fun x hx ↦ e.mem_target.2 hx)).congr (hmem.mono fun x hx ↦ ?_)
  have hx' : TotalSpace.mk' F x (s x) ∈ e.source := e.mem_source.2 hx
  simpa [Prod.ext_iff, e.coe_fst hx'] using e.left_inv hx'

/-- **Measurable sections are the measurable maps into the total space.** Over a second-countable
base, if the total space is pseudometrizable, then a section has a.e.-strongly measurable
coordinates in the bundle charts if and only if `x ↦ ⟨x, s x⟩` is a.e.-strongly measurable. -/
theorem aestronglyMeasurableSection_iff_aestronglyMeasurable_totalSpaceMk
    [PseudoMetrizableSpace (TotalSpace F E)] :
    AEStronglyMeasurableSection 𝕜 F μ s ↔
      AEStronglyMeasurable (fun x ↦ TotalSpace.mk' F x (s x)) μ := by
  -- The zero section embeds the base into the total space.
  have : PseudoMetrizableSpace B :=
    (Topology.IsInducing.of_comp (Trivialization.continuous_zeroSection 𝕜)
      (FiberBundle.continuous_proj F E) (.id : Topology.IsInducing (id : B → B))
      ).pseudoMetrizableSpace
  exact ⟨fun hs ↦ hs.aestronglyMeasurable_totalSpaceMk, .of_aestronglyMeasurable_totalSpaceMk⟩

end TauCeti
