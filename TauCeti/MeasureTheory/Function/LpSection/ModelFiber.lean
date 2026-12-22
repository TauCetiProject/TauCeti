/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Measurable
public import TauCeti.Topology.VectorBundle.CompactlySupportedSection
public import TauCeti.Topology.VectorBundle.ModelFiber

/-!
# Sections of a vector bundle and changes of the model fibre

A continuous linear equivalence `L : F ≃L[ℝ] F'` turns a vector bundle `E` with model fibre `F` into
one with model fibre `F'` (`FiberBundle.ofModelFiberHomeomorph`). The fibres, and hence the
sections, are the same. This file shows that the compactly supported continuous sections and the
a.e.-strongly measurable sections are the same for the two structures, so that a statement about
sections of a bundle of finite rank may be proved with a Euclidean model fibre.
-/

public section

noncomputable section

open Bundle MeasureTheory Topology

namespace TauCeti

variable {B F F' : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace (TotalSpace F' E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Changing the model fibre does not change the compactly supported continuous sections. -/
theorem mem_compactlySupportedSections_modelFiber_iff [FiberBundle F' E] [VectorBundle ℝ F' E]
    (hi : IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) {X : ∀ x, E x} :
    X ∈ compactlySupportedSections F' E ↔ X ∈ compactlySupportedSections F E := by
  rw [mem_compactlySupportedSections_iff, mem_compactlySupportedSections_iff, hi.continuous_iff]
  rfl

/-- Changing the model fibre by a continuous linear equivalence does not change the
a.e.-strongly measurable sections. -/
theorem aestronglyMeasurableSection_modelFiber_iff [MeasurableSpace B] {μ : Measure B}
    (L : F ≃L[ℝ] F')
    (hi : IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) {s : ∀ x, E x} :
    letI := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    letI := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
    AEStronglyMeasurableSection ℝ F' μ s ↔ AEStronglyMeasurableSection ℝ F μ s := by
  let := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  let := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  have hatlas := FiberBundle.trivializationAtlas_ofModelFiberHomeomorph F L.toHomeomorph hi
  have hcoord (t : Trivialization F (π F E)) [t.IsLinear ℝ] (x : B) :
      (t.transModelFiber L.toHomeomorph hi).continuousLinearMapAt ℝ x (s x) =
        L (t.continuousLinearMapAt ℝ x (s x)) := by
    rw [t.continuousLinearMapAt_transModelFiber L hi]
    rfl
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
