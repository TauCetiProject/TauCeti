/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.Data.Set.Image
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Order.Disjoint
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Realizing finite distributions on atomless spaces

A finite atomless measure can be pushed forward to any measure of the same mass on
a nonempty finite discrete space. The fibres are supplied by Sierpiński's partition
theorem `MeasureTheory.NoAtoms.exists_partition_measure_eq`, so no standard Borel
assumption on the source is needed.
-/

public section

open Set

namespace MeasureTheory.NoAtoms

/-- An atomless finite measure admits a measure-preserving map to every nonempty
finite discrete space of the same total mass. Target points may have zero mass. -/
theorem exists_measurePreserving_of_finite {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Finite ι] [Nonempty ι]
    {μ : Measure Ω} [NoAtoms μ] [IsFiniteMeasure μ] {ν : Measure ι}
    (hmass : μ univ = ν univ) : ∃ f : Ω → ι, MeasurePreserving f μ ν := by
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  have hsum : ∑ i, ν {e i} = μ univ := by
    rw [e.sum_comp (fun j ↦ ν {j}), hmass]
    simpa only [tsum_fintype] using ν.tsum_apply_singleton
  obtain ⟨t, ht, hd, hu, hν⟩ :=
    exists_partition_measure_eq MeasurableSet.univ (measure_ne_top μ _) _ hsum
  obtain ⟨g, hg⟩ := hd.exists_preimage_singleton_eq hu
  have hgm : Measurable g := measurable_to_countable' fun i ↦ hg i ▸ ht i
  have hf : Measurable (e ∘ g) := Measurable.of_discrete.comp hgm
  refine ⟨e ∘ g, hf, Measure.ext_of_singleton fun j ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [Measure.map_apply hf (measurableSet_singleton _), preimage_comp,
    e.injective.preimage_singleton i, hg, hν]

end MeasureTheory.NoAtoms
