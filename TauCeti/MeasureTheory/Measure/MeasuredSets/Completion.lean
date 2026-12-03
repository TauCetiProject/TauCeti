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

Completing a measure adds measurable sets, but adds no new classes of sets modulo null sets.
The inclusion of the original measurable sets preserves the symmetric-difference extended
distance, and an original set is inseparable from a completed one exactly when they agree almost
everywhere. On separation quotients the inclusion therefore induces a canonical isometric
equivalence, `MeasureTheory.Measure.completionMeasuredSetsIsometryEquiv`, which restricts to the
finite-measure subtypes as `MeasureTheory.Measure.completionFiniteMeasuredSetsIsometryEquiv`.
Each inverse sends a null measurable set to the class of any original measurable representative.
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

/-- The separation quotient map induced by an isometry is an isometry. -/
private theorem isometry_separationQuotient_map {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    Isometry (SeparationQuotient.map f) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  simp only [SeparationQuotient.map_mk hf.uniformContinuous, SeparationQuotient.edist_mk,
    hf.edist_eq]

/-- Inclusion into the completed measurable sets preserves the symmetric-difference distance. -/
theorem MeasuredSets.isometry_toCompletion : Isometry (MeasuredSets.toCompletion (μ := μ)) := by
  intro s t
  simp only [MeasuredSets.edist_def, MeasuredSets.coe_toCompletion]
  exact μ.completion_apply _

/-- An original measurable set is inseparable from a completed one exactly when the two sets
agree almost everywhere. -/
theorem MeasuredSets.inseparable_toCompletion_iff (s : MeasuredSets μ)
    (t : MeasuredSets μ.completion) :
    Inseparable s.toCompletion t ↔ (s : Set α) =ᵐ[μ] (t : Set (NullMeasurableSpace α μ)) := by
  rw [EMetric.inseparable_iff, MeasuredSets.edist_def, MeasuredSets.coe_toCompletion,
    Measure.coe_completion]
  exact measure_symmDiff_eq_zero_iff

/-- The inclusion of measurable sets induces an isometry on their separation quotients. -/
theorem MeasuredSets.isometry_map_toCompletion :
    Isometry (SeparationQuotient.map (MeasuredSets.toCompletion (μ := μ))) :=
  isometry_separationQuotient_map MeasuredSets.isometry_toCompletion

/-- Every completed measurable set has an original measurable representative modulo null sets,
so inclusion is onto on separation quotients. -/
theorem MeasuredSets.surjective_map_toCompletion :
    Function.Surjective (SeparationQuotient.map (MeasuredSets.toCompletion (μ := μ))) := by
  intro t
  obtain ⟨t, rfl⟩ := SeparationQuotient.surjective_mk t
  have ht : NullMeasurableSet (α := α) (t : Set (NullMeasurableSpace α μ)) μ := t.property
  obtain ⟨s, hs, hts⟩ := ht
  let s' : MeasuredSets μ := ⟨s, hs⟩
  refine ⟨SeparationQuotient.mk s', ?_⟩
  rw [SeparationQuotient.map_mk MeasuredSets.isometry_toCompletion.uniformContinuous,
    SeparationQuotient.mk_eq_mk, MeasuredSets.inseparable_toCompletion_iff]
  exact hts.symm

/-- Completing a measure does not change the space of measurable sets modulo null sets, with the
symmetric-difference extended distance. -/
noncomputable def Measure.completionMeasuredSetsIsometryEquiv (μ : Measure α) :
    SeparationQuotient (MeasuredSets μ) ≃ᵢ SeparationQuotient (MeasuredSets μ.completion) :=
  { Equiv.ofBijective (SeparationQuotient.map (MeasuredSets.toCompletion (μ := μ)))
      ⟨MeasuredSets.isometry_map_toCompletion.injective,
        MeasuredSets.surjective_map_toCompletion⟩ with
    isometry_toFun := MeasuredSets.isometry_map_toCompletion }

/-- The completion equivalence sends an original set to its own class in the completion. -/
@[simp]
theorem Measure.completionMeasuredSetsIsometryEquiv_mk (μ : Measure α) (s : MeasuredSets μ) :
    μ.completionMeasuredSetsIsometryEquiv (SeparationQuotient.mk s) =
      SeparationQuotient.mk s.toCompletion :=
  SeparationQuotient.map_mk MeasuredSets.isometry_toCompletion.uniformContinuous s

/-- The inverse equivalence sends a completed measurable set to any original measurable set
agreeing with it almost everywhere. -/
theorem Measure.completionMeasuredSetsIsometryEquiv_symm_mk (μ : Measure α)
    (s : MeasuredSets μ.completion) (t : MeasuredSets μ)
    (hst : (s : Set (NullMeasurableSpace α μ)) =ᵐ[μ] (t : Set α)) :
    μ.completionMeasuredSetsIsometryEquiv.symm (SeparationQuotient.mk s) =
      SeparationQuotient.mk t := by
  apply μ.completionMeasuredSetsIsometryEquiv.injective
  rw [IsometryEquiv.apply_symm_apply, Measure.completionMeasuredSetsIsometryEquiv_mk,
    SeparationQuotient.mk_eq_mk]
  exact ((MeasuredSets.inseparable_toCompletion_iff t s).2 hst.symm).symm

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
    Isometry μ.toCompletionFiniteMeasuredSets :=
  fun s t => MeasuredSets.isometry_toCompletion s.val t.val

/-- An original finite-measure set is inseparable from a completed one exactly when the two sets
agree almost everywhere. -/
theorem Measure.inseparable_toCompletionFiniteMeasuredSets_iff (μ : Measure α)
    (s : {s : MeasuredSets μ // μ s ≠ ∞})
    (t : {s : MeasuredSets μ.completion // μ (s : Set (NullMeasurableSpace α μ)) ≠ ∞}) :
    Inseparable (μ.toCompletionFiniteMeasuredSets s) t ↔
      (s.val : Set α) =ᵐ[μ] (t.val : Set (NullMeasurableSpace α μ)) := by
  exact (subtype_inseparable_iff _ _).trans (MeasuredSets.inseparable_toCompletion_iff s.val t.val)

/-- The inclusion of finite-measure sets induces an isometry on their separation quotients. -/
theorem Measure.isometry_map_toCompletionFiniteMeasuredSets (μ : Measure α) :
    Isometry (SeparationQuotient.map μ.toCompletionFiniteMeasuredSets) :=
  isometry_separationQuotient_map μ.isometry_toCompletionFiniteMeasuredSets

/-- Every completed finite-measure set has an original measurable representative modulo null
sets, so inclusion is onto on separation quotients. -/
theorem Measure.surjective_map_toCompletionFiniteMeasuredSets (μ : Measure α) :
    Function.Surjective (SeparationQuotient.map μ.toCompletionFiniteMeasuredSets) := by
  intro t
  obtain ⟨t, rfl⟩ := SeparationQuotient.surjective_mk t
  obtain ⟨s, hs, hts⟩ := t.val.property
  have hμs : μ s ≠ ∞ := by
    rw [← measure_congr hts]
    exact t.property
  refine ⟨SeparationQuotient.mk ⟨⟨s, hs⟩, hμs⟩, ?_⟩
  rw [SeparationQuotient.map_mk μ.isometry_toCompletionFiniteMeasuredSets.uniformContinuous,
    SeparationQuotient.mk_eq_mk, Measure.inseparable_toCompletionFiniteMeasuredSets_iff]
  exact hts.symm

/-- Completing a measure does not change the space of finite-measure sets modulo null sets,
with the symmetric-difference extended distance. -/
noncomputable def Measure.completionFiniteMeasuredSetsIsometryEquiv (μ : Measure α) :
    SeparationQuotient {s : MeasuredSets μ // μ s ≠ ∞} ≃ᵢ
      SeparationQuotient
        {s : MeasuredSets μ.completion // μ (s : Set (NullMeasurableSpace α μ)) ≠ ∞} :=
  { Equiv.ofBijective (SeparationQuotient.map μ.toCompletionFiniteMeasuredSets)
      ⟨μ.isometry_map_toCompletionFiniteMeasuredSets.injective,
        μ.surjective_map_toCompletionFiniteMeasuredSets⟩ with
    isometry_toFun := μ.isometry_map_toCompletionFiniteMeasuredSets }

/-- The finite-measure completion equivalence sends an original set to its own class in the
completion. -/
@[simp]
theorem Measure.completionFiniteMeasuredSetsIsometryEquiv_mk (μ : Measure α)
    (s : {s : MeasuredSets μ // μ s ≠ ∞}) :
    μ.completionFiniteMeasuredSetsIsometryEquiv (SeparationQuotient.mk s) =
      SeparationQuotient.mk (μ.toCompletionFiniteMeasuredSets s) :=
  SeparationQuotient.map_mk μ.isometry_toCompletionFiniteMeasuredSets.uniformContinuous s

/-- The inverse finite-measure equivalence sends a completed finite-measure set to any original
measurable set agreeing with it almost everywhere. -/
theorem Measure.completionFiniteMeasuredSetsIsometryEquiv_symm_mk (μ : Measure α)
    (s : {s : MeasuredSets μ.completion // μ (s : Set (NullMeasurableSpace α μ)) ≠ ∞})
    (t : {s : MeasuredSets μ // μ s ≠ ∞})
    (hst : (s.val : Set (NullMeasurableSpace α μ)) =ᵐ[μ] (t.val : Set α)) :
    μ.completionFiniteMeasuredSetsIsometryEquiv.symm (SeparationQuotient.mk s) =
      SeparationQuotient.mk t := by
  apply μ.completionFiniteMeasuredSetsIsometryEquiv.injective
  rw [IsometryEquiv.apply_symm_apply, Measure.completionFiniteMeasuredSetsIsometryEquiv_mk,
    SeparationQuotient.mk_eq_mk]
  exact ((μ.inseparable_toCompletionFiniteMeasuredSets_iff t s).2 hst.symm).symm

end MeasureTheory
