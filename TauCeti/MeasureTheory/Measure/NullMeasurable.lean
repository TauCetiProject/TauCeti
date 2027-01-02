/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Null-measurable maps, and maps and atoms of completed measures

The completion `μ.completion` of a measure lives on the type synonym `NullMeasurableSpace α μ`,
whose measurable sets are the `μ`-null-measurable sets. This file records how maps and atoms
interact with completions.

A quasi-measure-preserving map pulls null-measurable sets back to null-measurable sets, so it is
measurable between the completed σ-algebras, and a measure-preserving map stays measure preserving
between the completed measures. The completion has the same atoms as the measure, up to null
sets, so a measure has no atoms exactly when its completion has none, and the completion of a
finite measure is finite. The identity carries the completion of a measure to the measure, and
conversely when the measure is already complete.

A map is null-measurable exactly when it is measurable on the completed space, so null-measurability
of a map into a product can be checked on coordinates, over any index set. For almost everywhere
measurability this needs a countable index set.

## Main declarations

* `MeasureTheory.nullMeasurable_pi_iff`: a map into a product is null-measurable iff its
  coordinates are.
* `MeasureTheory.QuasiMeasurePreserving.measurable_completion`: quasi-measure-preserving
  maps are measurable between completed σ-algebras.
* `MeasureTheory.MeasurePreserving.completion`: measure preservation passes to completions.
* `MeasureTheory.Measure.completion.isFiniteMeasure`: the completion of a finite measure is finite.
* `MeasureTheory.Measure.noAtoms_completion_iff`: a measure has no atoms iff its completion has
  none.
* `MeasureTheory.Measure.measurePreserving_id_completion`: the identity carries `μ.completion`
  to `μ`; `MeasureTheory.Measure.measurePreserving_id_completion_symm` is the converse for a
  complete measure.
-/

public section

open Set

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → β}

/-- A map into a product, over an index set of any size, is null-measurable if and only if each of
its coordinates is. -/
theorem nullMeasurable_pi_iff {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {g : α → ∀ i, X i} : NullMeasurable g μ ↔ ∀ i, NullMeasurable (fun a ↦ g a i) μ :=
  -- `NullMeasurable` unfolds to measurability on the completed space `NullMeasurableSpace α μ`.
  measurable_pi_iff (α := NullMeasurableSpace α μ)

/-- A quasi-measure-preserving map is measurable between the completed σ-algebras: it pulls
null-measurable sets back to null-measurable sets. -/
theorem QuasiMeasurePreserving.measurable_completion (hf : QuasiMeasurePreserving f μ ν) :
    @Measurable (NullMeasurableSpace α μ) (NullMeasurableSpace β ν) _ _ f :=
  fun _ hs ↦ NullMeasurableSet.preimage hs hf

/-- A measure-preserving map is measure preserving between the completed measures. -/
theorem MeasurePreserving.completion (hf : MeasurePreserving f μ ν) :
    @MeasurePreserving (NullMeasurableSpace α μ) (NullMeasurableSpace β ν) _ _ f μ.completion
      ν.completion where
  measurable := hf.quasiMeasurePreserving.measurable_completion
  map_eq := by
    ext s hs
    rw [Measure.map_apply hf.quasiMeasurePreserving.measurable_completion hs]
    exact (μ.completion_apply _).trans ((hf.measure_preimage hs).trans (ν.completion_apply s).symm)

namespace Measure

/-- The completion of a finite measure is finite. -/
instance completion.isFiniteMeasure (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure μ.completion :=
  ⟨(μ.completion_apply univ).trans_lt (measure_lt_top μ univ)⟩

/-- A measure has no atoms if and only if its completion has none. -/
@[simp]
theorem noAtoms_completion_iff : NoAtoms μ.completion ↔ NoAtoms μ := by
  refine ⟨fun _ ↦ NoAtoms.mk' fun s hs hμs ↦ ?_, fun _ ↦ NoAtoms.mk' fun s hs hμs ↦ ?_⟩
  · obtain ⟨t, hts, -, ht₀, hts'⟩ := NoAtoms.exists_measurable_subset_lt (μ := μ.completion)
      hs.nullMeasurableSet (hμs.trans_eq (completion_apply μ s).symm)
    exact ⟨t, hts, ht₀.trans_eq (completion_apply μ t),
      (completion_apply μ t).symm.trans_lt (hts'.trans_eq (completion_apply μ s))⟩
  · -- `NoAtoms.exists_measurable_subset_lt₀` passes to a measurable subset `t` of `s`.
    obtain ⟨t, hts, -, ht₀, hts'⟩ := NoAtoms.exists_measurable_subset_lt₀ (μ := μ) hs
      (hμs.trans_eq (completion_apply μ s))
    exact ⟨t, hts, ht₀.trans_eq (completion_apply μ t).symm,
      (completion_apply μ t).trans_lt (hts'.trans_eq (completion_apply μ s).symm)⟩

/-- The identity from the completed space to the original space carries `μ.completion` to `μ`. -/
theorem measurePreserving_id_completion {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) :
    @MeasurePreserving Ω Ω (eventuallyMeasurableSpace m₀ (ae μ)) m₀ id μ.completion μ := by
  have hmeas := @measurable_id'' Ω m₀ (eventuallyMeasurableSpace m₀ (ae μ))
    le_eventuallyMeasurableSpace
  refine @MeasurePreserving.mk Ω Ω (eventuallyMeasurableSpace m₀ (ae μ)) m₀ id μ.completion μ
    hmeas ?_
  ext s hs
  exact (Measure.map_apply hmeas hs).trans (μ.completion_apply s)

/-- For a complete measure `μ`, the identity from the original space to the completed space
carries `μ` to `μ.completion`: every `μ`-null-measurable set is already measurable. -/
theorem measurePreserving_id_completion_symm (μ : Measure α) [μ.IsComplete] :
    @MeasurePreserving α (NullMeasurableSpace α μ) _ _ id μ μ.completion := by
  have hmeas : @Measurable α (NullMeasurableSpace α μ) _ _ id :=
    fun _ hs ↦ NullMeasurableSet.measurable_of_complete hs
  refine ⟨hmeas, ?_⟩
  ext s hs
  exact (Measure.map_apply hmeas hs).trans (μ.completion_apply s).symm

end Measure

end MeasureTheory
