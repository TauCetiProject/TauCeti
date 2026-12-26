/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight

/-!
# Tightness and proper maps

Mathlib's `MeasureTheory.IsTightMeasureSet.map` says that the images of a tight set of measures
under a continuous map to a Hausdorff space are tight. When the map is proper, the converse holds,
since preimages of compact sets are compact. So tightness of a set of measures can be checked on
their images.

## Main results

* `IsProperMap.isTightMeasureSet_image_map_iff`: the set of images of the measures of a set under a
  proper map to a Hausdorff space with its Borel σ-algebra is tight if and only if the set is.
-/

public section

open MeasureTheory Set

/-- **Tightness and proper maps.** Let `f` be a proper map from a space whose open sets are
measurable to a Hausdorff space with its Borel σ-algebra. The set of images under `f` of the
measures of a set `S` is tight if and only if `S` is tight. -/
theorem IsProperMap.isTightMeasureSet_image_map_iff {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : IsProperMap f) {S : Set (Measure X)} :
    IsTightMeasureSet (Measure.map f '' S) ↔ IsTightMeasureSet S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map hf.continuous⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h ⊢
  refine fun ε hε ↦ (h ε hε).imp' (f ⁻¹' ·) fun K ⟨hK, hKS⟩ ↦
    ⟨hf.isCompact_preimage hK, fun μ hμ ↦ ?_⟩
  rw [← preimage_compl]
  exact (Measure.le_map_apply hf.continuous.aemeasurable _).trans (hKS _ (mem_image_of_mem _ hμ))
