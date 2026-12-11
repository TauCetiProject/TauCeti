/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import Mathlib.Data.Set.Sigma

/-!
# Borel σ-algebra of a countable dependent sum

The Borel σ-algebra of a countable disjoint union is the final σ-algebra of its inclusions.
Consequently, a countable disjoint union of Borel spaces is a Borel space. Countability
ensures that unions of measurable pieces from the separate summands are measurable.
-/

public section

open MeasureTheory Set

variable {ι : Type*} {X : ι → Type*}

namespace TauCeti

/-- The Borel σ-algebra of a countable disjoint union is the final σ-algebra of its inclusions. -/
theorem borel_sigma [Countable ι] [∀ i, TopologicalSpace (X i)] :
    borel (Σ i, X i) = ⨅ i, (borel (X i)).map (Sigma.mk i) := by
  let : ∀ i, MeasurableSpace (X i) := fun i => borel (X i)
  let : ∀ i, BorelSpace (X i) := fun i => ⟨rfl⟩
  let : MeasurableSpace (Σ i, X i) := borel (Σ i, X i)
  let : BorelSpace (Σ i, X i) := ⟨rfl⟩
  apply le_antisymm
  · exact le_iInf fun i => (continuous_sigmaMk (i := i)).measurable.le_map
  · intro s hs
    have hs' := (@measurableSet_sigma_iff ι X (fun i => borel (X i)) s).mp hs
    rw [← Set.univ_sigma_preimage_mk s, Set.sigma_eq_biUnion]
    simp only [Set.mem_univ, iUnion_true]
    exact MeasurableSet.iUnion fun i =>
      (Topology.IsOpenEmbedding.sigmaMk (i := i)).measurableEmbedding.measurableSet_image.mpr
        (hs' i)

end TauCeti

/-- A countable disjoint union of Borel spaces is a Borel space. -/
instance Sigma.borelSpace [Countable ι] [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] : BorelSpace (Σ i, X i) where
  measurable_eq := by
    rw [TauCeti.borel_sigma]
    apply MeasurableSpace.ext
    intro s
    rw [TauCeti.measurableSet_sigma_iff]
    simp only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.map_def]
    exact forall_congr' fun i => by rw [← BorelSpace.measurable_eq (α := X i)]

