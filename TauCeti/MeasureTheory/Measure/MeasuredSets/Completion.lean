/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Finite-measure sets and completion

Completing a measure adds measurable sets, but adds no new classes of finite-measure sets
modulo null sets. The inclusion of the original measurable sets preserves the symmetric-difference
extended distance. On the separation quotients of the finite-measure subtypes it induces a
canonical isometric equivalence, `MeasureTheory.Measure.completionFiniteMeasuredSetsEquiv`.
The inverse sends a null measurable set to the class of any original measurable representative.
No finiteness or σ-finiteness assumption on the ambient measure is needed.

This allows the metric separability criterion for Bochner spaces to be transported between a
measure and its completion without choosing representatives for individual functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Definition 1.2.27 and Proposition 1.2.29.
-/

public section

open Set MeasureTheory
open scoped ENNReal symmDiff

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Regard an original measurable set as measurable for the completed measure. -/
def MeasuredSets.toCompletion (s : MeasuredSets μ) : MeasuredSets μ.completion :=
  ⟨(s : Set α), s.property.nullMeasurableSet⟩

@[simp]
theorem MeasuredSets.coe_toCompletion (s : MeasuredSets μ) :
    (s.toCompletion : Set (NullMeasurableSpace α μ)) = (s : Set α) := (rfl)

/-- Inclusion into the completed measurable sets preserves the symmetric-difference distance. -/
theorem Measure.isometry_measuredSets_toCompletion (μ : Measure α) :
    Isometry (MeasuredSets.toCompletion (μ := μ)) := by
  intro s t
  simp only [MeasuredSets.edist_def, MeasuredSets.coe_toCompletion]
  exact μ.completion_apply _

-- Use the original outer measure in the completed finite-measure predicate, so its type is
-- in simp normal form under Measure.coe_completion.
/-- The inclusion of original finite-measure sets into those of the completed measure. -/
def Measure.toCompletionFiniteMeasuredSets (μ : Measure α)
    (s : {s : MeasuredSets μ // μ s ≠ ∞}) :
    {s : MeasuredSets μ.completion // μ (s : Set (NullMeasurableSpace α μ)) ≠ ∞} :=
  ⟨s.val.toCompletion, by simpa only [MeasuredSets.coe_toCompletion] using s.property⟩

@[simp]
theorem Measure.coe_toCompletionFiniteMeasuredSets (μ : Measure α)
    (s : {s : MeasuredSets μ // μ s ≠ ∞}) :
    ((μ.toCompletionFiniteMeasuredSets s).val : Set (NullMeasurableSpace α μ)) =
      (s.val : Set α) := (rfl)

/-- Inclusion into the completed finite-measure sets is an isometry. -/
theorem Measure.isometry_toCompletionFiniteMeasuredSets (μ : Measure α) :
    Isometry μ.toCompletionFiniteMeasuredSets := by
  intro s t
  simp only [Subtype.edist_eq, MeasuredSets.edist_def,
    Measure.coe_toCompletionFiniteMeasuredSets]
  exact μ.completion_apply _

/-- The inclusion of finite-measure sets induces an isometry on their separation quotients. -/
theorem Measure.isometry_map_toCompletionFiniteMeasuredSets (μ : Measure α) :
    Isometry (SeparationQuotient.map μ.toCompletionFiniteMeasuredSets) := by
  intro s t
  obtain ⟨s, rfl⟩ := SeparationQuotient.surjective_mk s
  obtain ⟨t, rfl⟩ := SeparationQuotient.surjective_mk t
  simp only [SeparationQuotient.map_mk
    μ.isometry_toCompletionFiniteMeasuredSets.uniformContinuous, SeparationQuotient.edist_mk,
    μ.isometry_toCompletionFiniteMeasuredSets.edist_eq]

/-- Every completed finite-measure set has an original measurable representative modulo null
sets, so inclusion is onto on separation quotients. -/
theorem Measure.surjective_map_toCompletionFiniteMeasuredSets (μ : Measure α) :
    Function.Surjective (SeparationQuotient.map μ.toCompletionFiniteMeasuredSets) := by
  intro s
  obtain ⟨s, rfl⟩ := SeparationQuotient.surjective_mk s
  have hs : NullMeasurableSet (α := α) (s.val : Set (NullMeasurableSpace α μ)) μ := s.val.property
  obtain ⟨t, ht, hst⟩ := hs
  have hμt : μ t ≠ ∞ := by
    rw [← measure_congr hst]
    exact s.property
  refine ⟨SeparationQuotient.mk ⟨⟨t, ht⟩, hμt⟩, ?_⟩
  rw [SeparationQuotient.map_mk μ.isometry_toCompletionFiniteMeasuredSets.uniformContinuous,
    SeparationQuotient.mk_eq_mk, EMetric.inseparable_iff]
  simp only [Subtype.edist_eq, MeasuredSets.edist_def,
    Measure.coe_toCompletionFiniteMeasuredSets]
  exact (μ.completion_apply _).trans (measure_symmDiff_eq_zero_iff.mpr hst.symm)

/-- Completing a measure does not change the space of finite-measure sets modulo null sets,
with the symmetric-difference extended distance. -/
noncomputable def Measure.completionFiniteMeasuredSetsEquiv (μ : Measure α) :
    SeparationQuotient {s : MeasuredSets μ // μ s ≠ ∞} ≃ᵢ
      SeparationQuotient
        {s : MeasuredSets μ.completion // μ (s : Set (NullMeasurableSpace α μ)) ≠ ∞} :=
  { Equiv.ofBijective (SeparationQuotient.map μ.toCompletionFiniteMeasuredSets)
      ⟨μ.isometry_map_toCompletionFiniteMeasuredSets.injective,
        μ.surjective_map_toCompletionFiniteMeasuredSets⟩ with
    isometry_toFun := μ.isometry_map_toCompletionFiniteMeasuredSets }

/-- The completion equivalence sends an original set to its own class in the completion. -/
@[simp]
theorem Measure.completionFiniteMeasuredSetsEquiv_mk (μ : Measure α)
    (s : {s : MeasuredSets μ // μ s ≠ ∞}) :
    μ.completionFiniteMeasuredSetsEquiv (SeparationQuotient.mk s) =
      SeparationQuotient.mk (μ.toCompletionFiniteMeasuredSets s) := by
  exact SeparationQuotient.map_mk μ.isometry_toCompletionFiniteMeasuredSets.uniformContinuous s

/-- The inverse equivalence sends a completed finite-measure set to any original measurable set
agreeing with it almost everywhere. -/
theorem Measure.completionFiniteMeasuredSetsEquiv_symm_mk (μ : Measure α)
    (s : {s : MeasuredSets μ.completion // μ (s : Set (NullMeasurableSpace α μ)) ≠ ∞})
    (t : {s : MeasuredSets μ // μ s ≠ ∞})
    (hst : (s.val : Set (NullMeasurableSpace α μ)) =ᵐ[μ] (t.val : Set α)) :
    μ.completionFiniteMeasuredSetsEquiv.symm (SeparationQuotient.mk s) =
      SeparationQuotient.mk t := by
  apply μ.completionFiniteMeasuredSetsEquiv.injective
  rw [IsometryEquiv.apply_symm_apply, Measure.completionFiniteMeasuredSetsEquiv_mk,
    SeparationQuotient.mk_eq_mk, EMetric.inseparable_iff]
  simp only [Subtype.edist_eq, MeasuredSets.edist_def,
    Measure.coe_toCompletionFiniteMeasuredSets]
  exact (μ.completion_apply _).trans (measure_symmDiff_eq_zero_iff.mpr hst)

end MeasureTheory
