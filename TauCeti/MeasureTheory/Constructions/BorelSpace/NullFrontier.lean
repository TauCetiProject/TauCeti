/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Sets whose frontier is a null set

Weak convergence of finite measures gives convergence of the measures of the sets whose frontier is
a null set for the limit. This file proves two facts used to apply this to a rich class of sets.

## Main results

* `MeasureTheory.measure_frontier_iInter_eq_zero`: the frontier of a finite intersection of sets
  with null frontier is a null set.
* `MeasureTheory.borel_eq_generateFrom_measure_frontier_eq_zero`: for an s-finite measure on the
  real line, the Borel sets with null frontier generate the Borel σ-algebra.
-/

public section

open Set

namespace MeasureTheory

/-- If each of finitely many sets has a null frontier, then so does their intersection. -/
theorem measure_frontier_iInter_eq_zero {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [Finite ι] {s : ι → Set X} (h : ∀ i, μ (frontier (s i)) = 0) :
    μ (frontier (⋂ i, s i)) = 0 := by
  refine measure_mono_null ?_ (measure_iUnion_null h)
  have hs := finite_univ.frontier_biUnion_subset fun i ↦ (s i)ᶜ
  simpa only [mem_univ, iUnion_true, iInter_true, ← compl_iInter, frontier_compl] using hs

/-- For an s-finite measure on the real line, the Borel sets whose frontier is a null set generate
the Borel σ-algebra. -/
theorem borel_eq_generateFrom_measure_frontier_eq_zero (μ : Measure ℝ) [SFinite μ] :
    borel ℝ = .generateFrom {s | MeasurableSet s ∧ μ (frontier s) = 0} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
  · -- Only countably many points have positive mass.
    have hd : Dense {x : ℝ | 0 < μ {x}}ᶜ :=
      Set.Countable.dense_compl ℝ <| Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
        (fun x ↦ measurableSet_singleton x) fun _ _ h ↦ disjoint_singleton.2 h
    rw [hd.borel_eq_generateFrom_Ioc_mem]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    refine ⟨measurableSet_Ioc, ?_⟩
    rw [frontier_Ioc hab, ← singleton_union]
    exact measure_union_null (by simpa using ha) (by simpa using hb)
  · rw [← BorelSpace.measurable_eq (X := ℝ)]
    exact hs.1

end MeasureTheory
