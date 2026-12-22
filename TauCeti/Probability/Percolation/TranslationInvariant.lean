/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Translation invariance of bond percolation

Using `SimpleGraph.map_comap_map_fromEdgeSet_setBernoulli`,
`TauCeti.bondPercolation_map_comap_addRight` shows that translations of `ℤ^d` preserve
the bond percolation law. Then
`TauCeti.bondPercolation_real_setOf_supp_infinite_eq_percolationProb` identifies the probability
of an infinite open cluster at any vertex with `TauCeti.percolationProb`.
-/

public section

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval

namespace TauCeti

/-- Pulling back Bernoulli bond percolation on `ℤ^d` along translation by `x` preserves its law. -/
theorem bondPercolation_map_comap_addRight {d : ℕ} (p : I) (x : Fin d → ℤ) :
    (bondPercolation d p).map (SimpleGraph.comap (Equiv.addRight x)) = bondPercolation d p := by
  have hG : (latticeGraph d).comap (Equiv.addRight x) = latticeGraph d := by
    ext u v
    simp [latticeGraph_adj, Pi.add_apply]
  rw [bondPercolation_def]
  calc
    _ = setBer(((latticeGraph d).comap (Equiv.addRight x)).edgeSet, p).map fromEdgeSet :=
      map_comap_map_fromEdgeSet_setBernoulli (latticeGraph d) (Equiv.addRight x).toEmbedding p
    _ = _ := by rw [hG]

/-- In Bernoulli bond percolation on `ℤ^d`, the probability that the open cluster of `x` is
infinite is the percolation probability, defined using the cluster of the origin. -/
theorem bondPercolation_real_setOf_supp_infinite_eq_percolationProb {d : ℕ} (p : I)
    (x : Fin d → ℤ) :
    (bondPercolation d p).real {G | (G.connectedComponentMk x).supp.Infinite} =
      percolationProb d p := by
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addRight x
  have he : e 0 = x := zero_add x
  have hevent : SimpleGraph.comap e ⁻¹' {G | (G.connectedComponentMk 0).supp.Infinite} =
      {G | (G.connectedComponentMk x).supp.Infinite} := by
    ext G
    have hs : ((G.comap e).connectedComponentMk 0).supp =
        e ⁻¹' (G.connectedComponentMk x).supp := by
      ext v
      simp only [Set.mem_preimage, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      rw [← Iso.reachable_iff (φ := Iso.comap e G), Iso.comap_apply, Iso.comap_apply, he]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hs, ← e.image_symm_eq_preimage,
      Set.infinite_image_iff e.symm.injective.injOn]
  rw [← hevent, ← map_measureReal_apply (measurable_comap e)
    (measurableSet_setOf_supp_infinite 0), bondPercolation_map_comap_addRight p x,
    ← percolationProb_def]

end TauCeti
