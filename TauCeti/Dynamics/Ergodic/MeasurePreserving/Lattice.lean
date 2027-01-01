/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# Suprema, infima and differences of invariant measures

Let `f` be a self-map of a measurable space that preserves the measures `μ` and `ν`. If the
supremum `μ ⊔ ν` has finite mass, in particular if `μ` and `ν` are finite, then `f` also preserves
`μ ⊔ ν` and the difference `μ - ν`. For the infimum `μ ⊓ ν`, it suffices that the infimum itself
has finite mass. Thus the finite invariant measures of `f` form a lattice. No invertibility of
`f` is assumed.

Finiteness cannot be dropped. Let `f` be the translation by one on the union of two backward rays
that both lead to the origin of a forward ray. The counting measures of the two full lines are
invariant, but their supremum and infimum are not. At the origin, the pushforward of the
supremum has mass two and that of the infimum has mass zero, while both originally have mass one.

## Main results

* `MeasureTheory.MeasurePreserving.sup_measure`: the supremum of two invariant measures is
  invariant if it has finite mass.
* `MeasureTheory.MeasurePreserving.sub_measure`: the difference of two invariant measures is
  invariant if their supremum has finite mass.
* `MeasureTheory.MeasurePreserving.inf_measure`: the infimum of two invariant measures is
  invariant if it has finite mass.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → α}

/-- If `f` preserves `μ` and `ν`, and `μ ⊔ ν` has finite mass, then `f` preserves `μ ⊔ ν`. -/
theorem sup_measure (hμ : MeasurePreserving f μ μ) (hν : MeasurePreserving f ν ν)
    (h : (μ ⊔ ν) univ ≠ ∞) : MeasurePreserving f (μ ⊔ ν) (μ ⊔ ν) := by
  have hf := hμ.measurable
  have : IsFiniteMeasure (μ ⊔ ν) := ⟨h.lt_top⟩
  refine ⟨hf, (Measure.eq_of_le_of_measure_univ_eq (sup_le ?_ ?_) ?_).symm⟩
  · simpa only [hμ.map_eq] using Measure.map_mono (le_sup_left : μ ≤ μ ⊔ ν) hf
  · simpa only [hν.map_eq] using Measure.map_mono (le_sup_right : ν ≤ μ ⊔ ν) hf
  · rw [Measure.map_apply hf .univ, preimage_univ]

/-- If `f` preserves `μ` and `ν`, and `μ ⊔ ν` has finite mass, then `f` preserves the difference
`μ - ν`, whether or not `ν ≤ μ`. -/
theorem sub_measure (hμ : MeasurePreserving f μ μ) (hν : MeasurePreserving f ν ν)
    (h : (μ ⊔ ν) univ ≠ ∞) : MeasurePreserving f (μ - ν) (μ - ν) := by
  have hf := hμ.measurable
  have : IsFiniteMeasure (μ ⊔ ν) := ⟨h.lt_top⟩
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le (μ ⊔ ν) le_sup_right
  have hadd : μ - ν + ν = μ ⊔ ν := by
    have hsub : μ - ν = μ ⊔ ν - ν := by
      simp only [Measure.sub_def, sup_le_iff, Measure.le_add_left le_rfl, and_true]
    rw [hsub, Measure.sub_add_cancel_of_le le_sup_right]
  refine ⟨hf, (Measure.add_left_inj ν _ _).1 ?_⟩
  calc (μ - ν).map f + ν = (μ - ν + ν).map f := by rw [Measure.map_add _ _ hf, hν.map_eq]
    _ = μ - ν + ν := by rw [hadd, (hμ.sup_measure hν h).map_eq]

/-- If `f` preserves `μ` and `ν`, and `μ ⊓ ν` has finite mass, then `f` preserves `μ ⊓ ν`. -/
theorem inf_measure (hμ : MeasurePreserving f μ μ) (hν : MeasurePreserving f ν ν)
    (h : (μ ⊓ ν) univ ≠ ∞) : MeasurePreserving f (μ ⊓ ν) (μ ⊓ ν) := by
  have hf := hμ.measurable
  have : IsFiniteMeasure (μ ⊓ ν) := ⟨h.lt_top⟩
  refine ⟨hf, Measure.eq_of_le_of_measure_univ_eq (le_inf ?_ ?_) ?_⟩
  · simpa only [hμ.map_eq] using Measure.map_mono (inf_le_left : μ ⊓ ν ≤ μ) hf
  · simpa only [hν.map_eq] using Measure.map_mono (inf_le_right : μ ⊓ ν ≤ ν) hf
  · rw [Measure.map_apply hf .univ, preimage_univ]

end MeasureTheory.MeasurePreserving
