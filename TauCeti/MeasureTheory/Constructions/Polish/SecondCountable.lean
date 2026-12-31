/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Card
import TauCeti.Topology.MetricSpace.Cover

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

namespace TauCeti

/-- A metrizable topology on a standard Borel space is second countable if its open sets are
measurable. -/
theorem secondCountableTopology_of_standardBorelSpace (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X] :
    SecondCountableTopology X := by
  let := metrizableSpaceMetric X
  refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  -- An `ε`-dense set `D` of points with pairwise distances at least `ε`.
  obtain ⟨D, -, hsep, hcover⟩ :=
    TauCeti.Metric.exists_separated_forall_exists_dist_lt hε (univ : Set X)
  refine ⟨D, ?_, fun x ↦ (hcover x (mem_univ x)).imp fun y hy ↦ ⟨hy.1, hy.2.le⟩⟩
  -- All subsets of `D` are closed, hence measurable. If `D` were uncountable, it would be
  -- isomorphic to the Cantor space, which has a non-measurable subset.
  have hmeas {s : Set X} (hs : s ⊆ D) : MeasurableSet s :=
    (isClosed_of_pairwise_le_dist hε (hsep.mono hs)).measurableSet
  by_contra hunc
  have : StandardBorelSpace D := (hmeas subset_rfl).standardBorel
  let e : D ≃ᵐ (ℕ → Bool) := PolishSpace.measurableEquivNatBoolOfNotCountable hunc
  obtain ⟨B, hB⟩ := exists_not_measurableSet_of_continuum_lt_two_power (X := ℕ → Bool)
    (by simp [Cardinal.cantor])
  refine hB (e.symm.measurableSet_image.1 ?_)
  rw [← preimage_image_eq (e.symm '' B) Subtype.val_injective]
  exact measurable_subtypeVal (hmeas (Subtype.coe_image_subset D (e.symm '' B)))

end TauCeti
