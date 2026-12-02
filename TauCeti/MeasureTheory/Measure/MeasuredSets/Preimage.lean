/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Pullback of finite-measure sets modulo null sets

A measure-preserving map pulls finite-measure measurable sets back isometrically for the
symmetric-difference distance. This construction uses the finite-measure subtype of Mathlib's
`MeasuredSets`, with its inherited extended pseudometric, and descends to its separation
quotient. All distances in this subtype are finite, even when the ambient measures are not.

The quotient pullback respects identity and composition and depends only on the almost
everywhere class of the point map. If the point map is also a measurable embedding, both
pullbacks are onto. In particular, measure-preserving measurable equivalences induce
isometries onto between the spaces of finite-measure sets modulo null sets.

These maps allow approximation by measurable sets, and the associated separability
criteria for Bochner spaces, to be transported between measure spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Definition 1.2.27 and Proposition 1.2.29.
-/

public section

open Set MeasureTheory
open scoped symmDiff ENNReal

namespace MeasureTheory.MeasurePreserving

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ} {f : α → β} {g : β → γ}

/-- Pull back a finite-measure measurable set along a measure-preserving map. -/
def preimageFiniteMeasuredSets (hf : MeasurePreserving f μ ν)
    (s : {s : MeasuredSets ν // ν s ≠ ∞}) : {s : MeasuredSets μ // μ s ≠ ∞} :=
  ⟨⟨f ⁻¹' (s.val : Set β), hf.measurable s.val.property⟩,
    (hf.measure_preimage s.val.property.nullMeasurableSet).trans_ne s.property⟩

/-- The underlying set of a pullback is the ordinary inverse image. -/
@[simp]
theorem coe_preimageFiniteMeasuredSets (hf : MeasurePreserving f μ ν)
    (s : {s : MeasuredSets ν // ν s ≠ ∞}) :
    ((hf.preimageFiniteMeasuredSets s).val : Set α) = f ⁻¹' (s.val : Set β) := by
  rfl

/-- Pullback preserves the measure of a finite-measure set. -/
theorem measure_preimageFiniteMeasuredSets (hf : MeasurePreserving f μ ν)
    (s : {s : MeasuredSets ν // ν s ≠ ∞}) :
    μ (hf.preimageFiniteMeasuredSets s).val = ν s.val :=
  hf.measure_preimage s.val.property.nullMeasurableSet

/-- Pullback preserves the symmetric-difference extended distance, for arbitrary measures. -/
theorem isometry_preimageFiniteMeasuredSets (hf : MeasurePreserving f μ ν) :
    Isometry hf.preimageFiniteMeasuredSets := by
  intro s t
  simp only [Subtype.edist_eq, MeasuredSets.edist_def, coe_preimageFiniteMeasuredSets,
    ← preimage_symmDiff]
  exact hf.measure_preimage (s.val.property.symmDiff t.val.property).nullMeasurableSet

/-- Pullback along the identity fixes each finite-measure measurable set. -/
@[simp]
theorem preimageFiniteMeasuredSets_id (s : {s : MeasuredSets μ // μ s ≠ ∞}) :
    (MeasurePreserving.id μ).preimageFiniteMeasuredSets s = s := by
  rfl

/-- Pullback of finite-measure sets reverses composition. -/
theorem preimageFiniteMeasuredSets_comp (hg : MeasurePreserving g ν ρ)
    (hf : MeasurePreserving f μ ν) (s : {s : MeasuredSets ρ // ρ s ≠ ∞}) :
    (hg.comp hf).preimageFiniteMeasuredSets s =
      hf.preimageFiniteMeasuredSets (hg.preimageFiniteMeasuredSets s) := by
  rfl

/-- Pullback of finite-measure sets modulo null sets. The quotient carries the extended metric
induced by the measure of symmetric differences. -/
noncomputable def preimageFiniteMeasuredSetsQuotient (hf : MeasurePreserving f μ ν) :
    SeparationQuotient {s : MeasuredSets ν // ν s ≠ ∞} →
      SeparationQuotient {s : MeasuredSets μ // μ s ≠ ∞} :=
  SeparationQuotient.map hf.preimageFiniteMeasuredSets

/-- On a class represented by `s`, quotient pullback is represented by the inverse image of `s`. -/
@[simp]
theorem preimageFiniteMeasuredSetsQuotient_mk (hf : MeasurePreserving f μ ν)
    (s : {s : MeasuredSets ν // ν s ≠ ∞}) :
    hf.preimageFiniteMeasuredSetsQuotient (SeparationQuotient.mk s) =
      SeparationQuotient.mk (hf.preimageFiniteMeasuredSets s) :=
  SeparationQuotient.map_mk hf.isometry_preimageFiniteMeasuredSets.uniformContinuous s

/-- Pullback is an isometry on finite-measure sets modulo null sets. In particular it is
injective, without any injectivity assumption on the point map. -/
theorem isometry_preimageFiniteMeasuredSetsQuotient (hf : MeasurePreserving f μ ν) :
    Isometry hf.preimageFiniteMeasuredSetsQuotient := by
  intro s t
  obtain ⟨s, rfl⟩ := SeparationQuotient.surjective_mk s
  obtain ⟨t, rfl⟩ := SeparationQuotient.surjective_mk t
  simpa only [preimageFiniteMeasuredSetsQuotient_mk, SeparationQuotient.edist_mk] using
    hf.isometry_preimageFiniteMeasuredSets s t

/-- Identity pullback fixes every class of finite-measure sets. -/
@[simp]
theorem preimageFiniteMeasuredSetsQuotient_id
    (s : SeparationQuotient {s : MeasuredSets μ // μ s ≠ ∞}) :
    (MeasurePreserving.id μ).preimageFiniteMeasuredSetsQuotient s = s := by
  obtain ⟨s, rfl⟩ := SeparationQuotient.surjective_mk s
  simp only [preimageFiniteMeasuredSetsQuotient_mk, preimageFiniteMeasuredSets_id]

/-- Pullback of classes of finite-measure sets reverses composition. -/
theorem preimageFiniteMeasuredSetsQuotient_comp (hg : MeasurePreserving g ν ρ)
    (hf : MeasurePreserving f μ ν)
    (s : SeparationQuotient {s : MeasuredSets ρ // ρ s ≠ ∞}) :
    (hg.comp hf).preimageFiniteMeasuredSetsQuotient s =
      hf.preimageFiniteMeasuredSetsQuotient (hg.preimageFiniteMeasuredSetsQuotient s) := by
  obtain ⟨s, rfl⟩ := SeparationQuotient.surjective_mk s
  simp only [preimageFiniteMeasuredSetsQuotient_mk]
  exact congrArg SeparationQuotient.mk (hg.preimageFiniteMeasuredSets_comp hf s)

/-- Almost everywhere equal point maps induce identical quotient pullbacks. -/
theorem preimageFiniteMeasuredSetsQuotient_congr_ae (hf : MeasurePreserving f μ ν)
    {f' : α → β} (hf' : MeasurePreserving f' μ ν) (h : f =ᵐ[μ] f') :
    hf.preimageFiniteMeasuredSetsQuotient = hf'.preimageFiniteMeasuredSetsQuotient := by
  funext s
  obtain ⟨s, rfl⟩ := SeparationQuotient.surjective_mk s
  simp only [preimageFiniteMeasuredSetsQuotient_mk, SeparationQuotient.mk_eq_mk,
    EMetric.inseparable_iff, Subtype.edist_eq, MeasuredSets.edist_def,
    coe_preimageFiniteMeasuredSets]
  exact measure_symmDiff_eq_zero_iff.2 (h.preimage (s.val : Set β))

/-- If the point map is a measurable embedding, every finite-measure measurable set is the
pullback of one: take its image under the embedding. -/
theorem surjective_preimageFiniteMeasuredSets (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) : Function.Surjective hf.preimageFiniteMeasuredSets := by
  intro s
  have hm : MeasurableSet (f '' (s.val : Set α)) := he.measurableSet_image.2 s.val.property
  have hpre : f ⁻¹' (f '' (s.val : Set α)) = (s.val : Set α) :=
    he.injective.preimage_image _
  have hfin : ν (f '' (s.val : Set α)) ≠ ∞ := by
    rw [← hf.measure_preimage hm.nullMeasurableSet, hpre]
    exact s.property
  refine ⟨⟨⟨f '' (s.val : Set α), hm⟩, hfin⟩, ?_⟩
  exact Subtype.ext (Subtype.ext hpre)

/-- A measure-preserving measurable embedding induces an isometry onto on finite-measure sets
modulo null sets. -/
theorem surjective_preimageFiniteMeasuredSetsQuotient (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) :
    Function.Surjective hf.preimageFiniteMeasuredSetsQuotient := by
  intro s
  obtain ⟨s, rfl⟩ := SeparationQuotient.surjective_mk s
  obtain ⟨t, rfl⟩ := hf.surjective_preimageFiniteMeasuredSets he s
  exact ⟨SeparationQuotient.mk t, hf.preimageFiniteMeasuredSetsQuotient_mk t⟩

end MeasureTheory.MeasurePreserving
