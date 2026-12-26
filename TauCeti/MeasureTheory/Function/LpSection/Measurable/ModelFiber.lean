/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
public import TauCeti.Topology.VectorBundle.ModelFiber

/-!
# Measurable sections of a vector bundle and changes of the model fibre

Over `𝕜 = ℝ` or `ℂ`, a continuous linear equivalence `L : F ≃L[𝕜] F'` turns a vector bundle `E`
with model fibre `F` into one with model fibre `F'` (`FiberBundle.ofModelFiberHomeomorph`), whose
total space has the topology induced from the old one along the identity of points. The fibres, and
hence the sections, are the same. This file shows that the a.e.-strongly measurable
sections are the same for the two structures
(`ContinuousLinearEquiv.aestronglyMeasurableSection_modelFiber_iff`), so that a statement about
sections of a bundle of finite rank may be proved with a Euclidean model fibre. The compactly
supported continuous sections are the same as well, by
`Topology.IsInducing.mem_compactlySupportedSections_modelFiber_iff` in
`TauCeti.Topology.VectorBundle.CompactlySupportedSection`.
-/

public section

noncomputable section

open Bundle MeasureTheory Topology

namespace TauCeti

variable {𝕜 B F F' : Type*} [RCLike 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace (TotalSpace F' E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- Changing the model fibre by a continuous linear equivalence `F ≃L[𝕜] F'` does not change the
a.e.-strongly measurable sections, when the total space with model fibre `F'` carries the topology
induced from the one with model fibre `F` along the identity of points. -/
theorem _root_.ContinuousLinearEquiv.aestronglyMeasurableSection_modelFiber_iff
    [MeasurableSpace B] {μ : Measure B} (L : F ≃L[𝕜] F')
    (hi : IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) {s : ∀ x, E x} :
    letI := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    letI := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
    AEStronglyMeasurableSection 𝕜 F' μ s ↔ AEStronglyMeasurableSection 𝕜 F μ s := by
  let := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  let := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  have hatlas := FiberBundle.trivializationAtlas_ofModelFiberHomeomorph F L.toHomeomorph hi
  have hcoord (t : Trivialization F (π F E)) [t.IsLinear 𝕜] (x : B) :
      (t.transModelFiber L.toHomeomorph hi).continuousLinearMapAt 𝕜 x (s x) =
        L (t.continuousLinearMapAt 𝕜 x (s x)) := by
    rw [t.continuousLinearMapAt_transModelFiber L hi, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  constructor
  · refine fun h ↦ .mk fun t ht ↦ ?_
    have : MemTrivializationAtlas (t.transModelFiber L.toHomeomorph hi) :=
      ⟨hatlas ▸ Set.mem_image_of_mem _ ht.out⟩
    have h' := L.symm.continuous.comp_aestronglyMeasurable
      (h.aestronglyMeasurable_continuousLinearMapAt (t.transModelFiber L.toHomeomorph hi))
    rw [Trivialization.transModelFiber_baseSet] at h'
    refine h'.congr (.of_forall fun x ↦ ?_)
    exact (congrArg L.symm (hcoord t x)).trans (L.symm_apply_apply _)
  · refine fun h ↦ .mk fun t' ht' ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hatlas ▸ ht'.out
    have : MemTrivializationAtlas t := ⟨ht⟩
    have h' := L.continuous.comp_aestronglyMeasurable
      (h.aestronglyMeasurable_continuousLinearMapAt t)
    simp only [Trivialization.transModelFiber_baseSet]
    exact h'.congr (.of_forall fun x ↦ (hcoord t x).symm)

end TauCeti
