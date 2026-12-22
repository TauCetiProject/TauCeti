/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import TauCeti.Topology.EMetricSpace.SeparationQuotient

/-!
# Measurable sets modulo null sets and completion

Completing a measure adds measurable sets, but adds no new classes of sets modulo null sets.
The inclusion of the original measurable sets preserves the symmetric-difference extended
distance, and an original set is inseparable from a completed one exactly when they agree almost
everywhere. On separation quotients the inclusion therefore induces a canonical isometric
equivalence, `MeasureTheory.Measure.completionMeasuredSetsIsometryEquiv`, whose inverse sends a
null measurable set to the class of any original measurable representative. No finiteness or
σ-finiteness assumption on the ambient measure is needed. The finite-measure counterpart is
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
  rw [EMetric.inseparable_iff, MeasuredSets.edist_def, MeasuredSets.coe_toCompletion,
    Measure.coe_completion]
  exact measure_symmDiff_eq_zero_iff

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
  rw [IsometryEquiv.symm_apply_eq, eq_comm, Measure.completionMeasuredSetsIsometryEquiv_mk,
    SeparationQuotient.mk_eq_mk, MeasuredSets.inseparable_toCompletion_iff]
  exact hst.symm

end MeasureTheory
