/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import TauCeti.MeasureTheory.Measure.MeasuredSets.Basic
public import TauCeti.Topology.EMetricSpace.SeparationQuotient

/-!
# Measurable sets modulo null sets and completion

Completing a measure adds measurable sets, but adds no new classes of sets modulo null sets.
The inclusion of the original measurable sets preserves the symmetric-difference extended
distance, and an original set is inseparable from a completed one exactly when they agree almost
everywhere. On separation quotients the inclusion is therefore an isometric bijection
(`MeasureTheory.MeasuredSets.isometry_map_toCompletion` and
`MeasureTheory.MeasuredSets.surjective_map_toCompletion`); the resulting equivalence of measure
algebras is `TauCeti.MeasureAlgebra.completionIsometryEquiv`. No finiteness or σ-finiteness
assumption on the ambient measure is needed. The finite-measure counterpart is
`TauCeti.FiniteMeasuredSets.completionIsometryEquiv`.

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
theorem MeasuredSets.isometry_toCompletion : Isometry (MeasuredSets.toCompletion (μ := μ)) := by
  intro s t
  simp only [MeasuredSets.edist_def, MeasuredSets.coe_toCompletion]
  exact μ.completion_apply _

/-- An original measurable set is inseparable from a completed one exactly when the two sets
agree almost everywhere. -/
theorem MeasuredSets.inseparable_toCompletion_iff (s : MeasuredSets μ)
    (t : MeasuredSets μ.completion) :
    Inseparable s.toCompletion t ↔ (s : Set α) =ᵐ[μ] (t : Set (NullMeasurableSpace α μ)) := by
  rw [MeasuredSets.inseparable_iff_ae_eq, MeasuredSets.coe_toCompletion, Measure.ae_completion]
  -- `NullMeasurableSpace α μ` is a type synonym of `α`, so the two sides are the same almost
  -- everywhere equality, stated for sets in `NullMeasurableSpace α μ` and for sets in `α`.
  rfl

/-- The inclusion of measurable sets induces an isometry on their separation quotients. -/
theorem MeasuredSets.isometry_map_toCompletion :
    Isometry (SeparationQuotient.map (MeasuredSets.toCompletion (μ := μ))) :=
  MeasuredSets.isometry_toCompletion.separationQuotient_map

/-- Every completed measurable set has an original measurable representative modulo null sets,
so inclusion is onto on separation quotients. -/
theorem MeasuredSets.surjective_map_toCompletion :
    Function.Surjective (SeparationQuotient.map (MeasuredSets.toCompletion (μ := μ))) := by
  intro t
  obtain ⟨t, rfl⟩ := SeparationQuotient.surjective_mk t
  let t' : Set α := (t : Set (NullMeasurableSpace α μ))
  -- `NullMeasurableSet t' μ` is defined as measurability in `NullMeasurableSpace α μ`.
  have ht : NullMeasurableSet t' μ := t.property
  let s : MeasuredSets μ := ⟨toMeasurable μ t', measurableSet_toMeasurable μ t'⟩
  refine ⟨SeparationQuotient.mk s, ?_⟩
  rw [SeparationQuotient.map_mk MeasuredSets.isometry_toCompletion.uniformContinuous,
    SeparationQuotient.mk_eq_mk, MeasuredSets.inseparable_toCompletion_iff]
  exact ht.toMeasurable_ae_eq

end MeasureTheory
