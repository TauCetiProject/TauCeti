/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Cover
import TauCeti.MeasureTheory.MeasurableSpace.Card

/-!
# A metrizable standard Borel space is second countable

A standard Borel space carries only a `σ`-algebra, which is the Borel `σ`-algebra of some Polish
topology. If the space also has a metrizable topology whose open sets are measurable, this topology
is second countable: it cannot have too many open sets.

## Main results

* `TauCeti.secondCountableTopology_of_standardBorelSpace`

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995.
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped NNReal

namespace TauCeti

/-- A metrizable topology on a standard Borel space is second countable if its open sets are
measurable. -/
theorem secondCountableTopology_of_standardBorelSpace (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X] :
    SecondCountableTopology X := by
  let := metrizableSpaceMetric X
  refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  lift ε to ℝ≥0 using hε.le
  -- A maximal set `D` of points with pairwise distances greater than `ε` is `ε`-dense.
  obtain ⟨D, hD⟩ := zorn_subset {N : Set X | N ⊆ univ ∧ IsSeparated ε N} fun c hc hchain ↦
    ⟨⋃₀ c, ⟨subset_univ _, (pairwise_sUnion hchain.directedOn).2 fun s hs ↦ (hc hs).2⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
  have hcover (x : X) : ∃ y ∈ D, dist x y ≤ ε := by
    obtain ⟨y, hy, hxy⟩ := IsCover.of_maximal_isSeparated hD (mem_univ x)
    exact ⟨y, hy, edist_le_coe.1 hxy⟩
  refine ⟨D, ?_, hcover⟩
  -- All subsets of `D` are closed, hence measurable. If `D` were uncountable, it would be
  -- isomorphic to the Cantor space, which has a non-measurable subset.
  have hmeas {s : Set X} (hs : s ⊆ D) : MeasurableSet s := by
    refine (isClosed_of_pairwise_le_dist hε fun x hx y hy hxy ↦ ?_).measurableSet
    exact (not_le.1 fun h ↦ (hD.1.2 (hs hx) (hs hy) hxy).not_ge (edist_le_coe.2 h)).le
  by_contra hunc
  have : StandardBorelSpace D := (hmeas subset_rfl).standardBorel
  let e : D ≃ᵐ (ℕ → Bool) := PolishSpace.measurableEquivNatBoolOfNotCountable hunc
  obtain ⟨B, hB⟩ := exists_not_measurableSet_of_continuum_le (X := ℕ → Bool) (by simp)
  refine hB (e.symm.measurableSet_image.1 ?_)
  rw [← preimage_image_eq (e.symm '' B) Subtype.val_injective]
  exact measurable_subtypeVal (hmeas (Subtype.coe_image_subset D (e.symm '' B)))

end TauCeti
