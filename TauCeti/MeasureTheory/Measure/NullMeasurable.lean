/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Maps and atoms of completed measures

The completion `μ.completion` of a measure lives on the type synonym `NullMeasurableSpace α μ`,
whose measurable sets are the `μ`-null-measurable sets. This file records how maps and atoms
interact with completions.

A quasi-measure-preserving map pulls null-measurable sets back to null-measurable sets, so it is
measurable between the completed σ-algebras, and a measure-preserving map stays measure preserving
between the completed measures. The completion has the same atoms as the measure, up to null
sets, so a measure has no atoms exactly when its completion has none. A measurable set for a
completed measure is null-measurable for the original measure, which identifies the completion of a
completion with the completion.

## Main declarations

* `MeasureTheory.QuasiMeasurePreserving.measurable_completion`: quasi-measure-preserving
  maps are measurable between completed σ-algebras.
* `MeasureTheory.MeasurePreserving.completion`: measure preservation passes to completions.
* `MeasureTheory.Measure.noAtoms_completion_iff`: a measure has no atoms iff its completion has
  none.
* `MeasureTheory.Measure.measurePreserving_id_completion_completion`: the identity carries the
  completion of `μ.completion` to `μ.completion`.
-/

public section

open Set

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → β}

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
    -- The completed measures agree with `μ` and `ν` on every set (`Measure.coe_completion`).
    exact hf.measure_preimage hs

namespace Measure

/-- A measure has no atoms if and only if its completion has none. -/
theorem noAtoms_completion_iff : NoAtoms μ.completion ↔ NoAtoms μ := by
  refine ⟨fun h ↦ ⟨fun s hs ↦ h.not_isAtom s ?_⟩, fun h ↦ ⟨fun s hs ↦ ?_⟩⟩
  · exact ⟨hs.measurableSet.nullMeasurableSet, hs.pos,
      fun t hts _ ↦ hs.measure_eq_zero_or_eq hts⟩
  · -- Replace the null-measurable atom by a measurable subset equal to it almost everywhere.
    obtain ⟨t, hts, ht, hst⟩ :=
      NullMeasurableSet.exists_measurable_subset_ae_eq (μ := μ) hs.measurableSet
    have hμ : μ t = μ s := measure_congr hst
    refine h.not_isAtom t ⟨ht, hμ ▸ hs.pos, fun u hut hu ↦ ?_⟩
    rw [hμ]
    exact hs.measure_eq_zero_or_eq' u (hut.trans hts) hu.nullMeasurableSet

/-- The identity is measurable from the completed σ-algebra of `μ.completion` to that of `μ`. -/
theorem measurable_id_completion_completion :
    @Measurable (NullMeasurableSpace (NullMeasurableSpace α μ) μ.completion)
      (NullMeasurableSpace α μ) _ _ id :=
  fun _ hs ↦ MeasurableSet.nullMeasurableSet (μ := μ.completion) hs

/-- The identity is measurable from the completed σ-algebra of `μ` to that of `μ.completion`:
`μ.completion` is complete, so its null-measurable sets are measurable for it. -/
theorem measurable_id_completion_completion_symm :
    @Measurable (NullMeasurableSpace α μ)
      (NullMeasurableSpace (NullMeasurableSpace α μ) μ.completion) _ _ id :=
  fun _ hs ↦ NullMeasurableSet.measurable_of_complete (μ := μ.completion) hs

/-- The identity is measure preserving from the completion of `μ.completion` to `μ.completion`:
completing a measure a second time adds no new measurable sets. -/
theorem measurePreserving_id_completion_completion :
    @MeasurePreserving (NullMeasurableSpace (NullMeasurableSpace α μ) μ.completion)
      (NullMeasurableSpace α μ) _ _ id μ.completion.completion μ.completion where
  measurable := measurable_id_completion_completion
  map_eq := by
    ext s hs
    rw [Measure.map_apply measurable_id_completion_completion hs]
    -- Both completed measures agree with `μ` on every set (`Measure.coe_completion`).
    rfl

/-- The identity is measure preserving from `μ.completion` to the completion of `μ.completion`. -/
theorem measurePreserving_id_completion_completion_symm :
    @MeasurePreserving (NullMeasurableSpace α μ)
      (NullMeasurableSpace (NullMeasurableSpace α μ) μ.completion) _ _ id μ.completion
      μ.completion.completion where
  measurable := measurable_id_completion_completion_symm
  map_eq := by
    ext s hs
    rw [Measure.map_apply measurable_id_completion_completion_symm hs]
    -- Both completed measures agree with `μ` on every set (`Measure.coe_completion`).
    rfl

end Measure

end MeasureTheory
