/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.NonemptyCompacts

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import TauCeti.Topology.Sets.Compacts

/-!
# Compact grains as random closed sets

The Borel σ-algebra of the Vietoris topology on nonempty compact sets agrees with the
restriction of the Fell σ-algebra on closed sets. In a metric space the Vietoris topology is
the topology of the Hausdorff metric. The topologies themselves need not agree: on the real
line, the compact sets `{0, n}` converge to `{0}` in the Fell topology only.

`TauCeti.measurableEmbedding_fell_toCloseds` proves the agreement of
σ-algebras for locally compact, second-countable Hausdorff spaces, in particular proper metric
spaces. Thus compact grains can be treated as random closed sets without changing their
measurable structure. The nonempty compact closed sets also form a Fell-measurable set
(`TauCeti.measurableSet_fell_setOf_isCompact_and_nonempty`). Hence a measure on the nonempty
compact sets that is finite on the sets hitting a given compact set is determined by its values on
these hitting sets (`MeasureTheory.Measure.ext_of_nonemptyCompacts_inter_nonempty`).

The forward measurability needs only the Hausdorff property. For the embedding, the Vietoris
space of nonempty compact sets is Polish, and the Fell σ-algebra is countably separated;
Mathlib's Lusin–Souslin theorem then gives measurability of images.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008,
  Lemma 2.1.2 and Theorem 2.4.1.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7, Cambridge
  University Press, 2018, Lemma 17.9, p. 183.
-/

public section

open MeasureTheory Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [T2Space X]

namespace TauCeti

open TopologicalSpace.NonemptyCompacts

attribute [local instance] compactsMeasurableSpace fellMeasurableSpace

/-- A nonempty compact set, viewed as a closed set, is measurable from the Vietoris Borel
σ-algebra to the Fell σ-algebra. -/
theorem measurable_fell_toCloseds : Measurable (toCloseds (X := X)) := by
  have : BorelSpace (NonemptyCompacts X) := borelSpace_nonemptyCompacts X
  refine measurable_fell_iff.2 fun C hC ↦ ?_
  simpa only [coe_toCloseds, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty,
    compl_ofPred] using
    (isClosed_inter_nonempty_of_isClosed hC.isClosed).measurableSet.compl

/-- The inclusion of the nonempty compact sets into the closed sets is a measurable embedding
for the Vietoris Borel and Fell σ-algebras in a locally compact, second-countable Hausdorff
space. In particular these σ-algebras agree on the nonempty compact sets. -/
theorem measurableEmbedding_fell_toCloseds [LocallyCompactSpace X] [SecondCountableTopology X] :
    MeasurableEmbedding (toCloseds (X := X)) := by
  let : TopologicalSpace (Closeds X) := fellTopology X
  have : BorelSpace (Closeds X) := ⟨(fellMeasurableSpace_eq (X := X)).1⟩
  have : T2Space (Closeds X) := t2Space_fell
  have : SecondCountableTopology (Closeds X) := secondCountableTopology_fell
  have : BorelSpace (NonemptyCompacts X) := borelSpace_nonemptyCompacts X
  have : PolishSpace (NonemptyCompacts X) :=
    polishSpace_of_weaklyLocallyCompactSpace (NonemptyCompacts X)
  exact measurable_fell_toCloseds.measurableEmbedding toCloseds_injective

/-- The nonempty compact closed sets form a measurable set for the Fell σ-algebra. -/
theorem measurableSet_fell_setOf_isCompact_and_nonempty
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    MeasurableSet[fellMeasurableSpace X]
      {F : Closeds X | IsCompact (F : Set X) ∧ (F : Set X).Nonempty} := by
  simpa only [NonemptyCompacts.range_toCloseds] using
    (measurableEmbedding_fell_toCloseds (X := X)).measurableSet_range

end TauCeti

attribute [local instance] TauCeti.compactsMeasurableSpace TauCeti.fellMeasurableSpace

/-- **Uniqueness from hitting sets.** In a locally compact, second-countable Hausdorff space, a
measure on the nonempty compact sets that is finite on the set of those hitting `C`, for every
compact set `C`, is determined by these values. -/
theorem MeasureTheory.Measure.ext_of_nonemptyCompacts_inter_nonempty [LocallyCompactSpace X]
    [SecondCountableTopology X] {μ ν : Measure (NonemptyCompacts X)}
    (hfin : ∀ C : Set X, IsCompact C →
      μ {K : NonemptyCompacts X | ((K : Set X) ∩ C).Nonempty} ≠ ⊤)
    (h : ∀ C : Set X, IsCompact C → μ {K : NonemptyCompacts X | ((K : Set X) ∩ C).Nonempty} =
      ν {K : NonemptyCompacts X | ((K : Set X) ∩ C).Nonempty}) : μ = ν := by
  have hemb := TauCeti.measurableEmbedding_fell_toCloseds (X := X)
  have hbot : NonemptyCompacts.toCloseds ⁻¹' {(⊥ : Closeds X)} = ∅ :=
    eq_empty_of_forall_notMem fun K hK ↦ K.nonempty.ne_empty (congrArg SetLike.coe hK)
  refine hemb.map_injective (ext_of_fell_inter_nonempty ?_ ?_ ?_)
  · simpa only [hemb.map_apply, preimage_ofPred_eq, NonemptyCompacts.coe_toCloseds] using hfin
  · simpa only [hemb.map_apply, preimage_ofPred_eq, NonemptyCompacts.coe_toCloseds] using h
  · simp only [hemb.map_apply, hbot, measure_empty]
