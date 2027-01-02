/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Bijections preserve counting measure

A measurable bijection `f : α → β` maps counting measure on `α` to counting measure on `β`: the
preimage of a measurable set under a bijection has the same cardinality as the set. In particular
every permutation of a discrete measurable space preserves counting measure.
-/

public section

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A measurable bijection preserves counting measure. -/
theorem measurePreserving_count {f : α → β} (hf : Measurable f) (hbij : f.Bijective) :
    MeasurePreserving f count count := by
  refine ⟨hf, ?_⟩
  ext s hs
  rw [map_apply hf hs, count_apply hs, count_apply (hf hs), Set.encard_preimage_of_bijective hbij]

end MeasureTheory.Measure

open MeasureTheory Set

/-- A measurable embedding transports counting measure on any set to counting measure
on its image. -/
theorem MeasurableEmbedding.map_restrict_count {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (hf : MeasurableEmbedding f) (s : Set α) :
    (Measure.count.restrict s).map f = Measure.count.restrict (f '' s) := by
  have hc : Measure.count.comap f = Measure.count := by
    ext t ht
    rw [hf.comap_apply, Measure.count_apply (hf.measurableSet_image.2 ht), Measure.count_apply ht,
      hf.injective.encard_image]
  rw [← Measure.restrict_restrict_of_subset (image_subset_range f s), ← hf.map_comap, hc,
    hf.restrict_map, preimage_image_eq _ hf.injective]
