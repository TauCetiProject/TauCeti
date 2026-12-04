/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph

/-!
# Translation invariance of bond percolation

The law obtained by applying `SimpleGraph.fromEdgeSet` to a Bernoulli random edge set
commutes with relabeling the vertices by an embedding
(`SimpleGraph.map_comap_fromEdgeSet_setBernoulli`). On `ℤ^d`, translation thus preserves
`TauCeti.bondPercolation`, and `TauCeti.bondPercolation_real_supp_infinite_eq` identifies the
probability of an infinite open cluster at any vertex with `TauCeti.percolationProb`.
-/

public section

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval

/-- Pulling back a random graph obtained by Bernoulli sampling of the edges of `G` along a
vertex embedding is equivalent in law to sampling the edges of the pulled-back graph. -/
theorem SimpleGraph.map_comap_fromEdgeSet_setBernoulli {V W : Type*} (G : SimpleGraph W)
    (e : V ↪ W) (p : I) :
    (setBer(G.edgeSet, p).map fromEdgeSet).map (SimpleGraph.comap e) =
      setBer((G.comap e).edgeSet, p).map fromEdgeSet := by
  have hedge : (G.comap e).edgeSet = e.sym2Map ⁻¹' G.edgeSet :=
    edgeSet_comap G e
  have hcomp : SimpleGraph.comap e ∘ fromEdgeSet =
      fromEdgeSet ∘ (fun s : Set (Sym2 W) => e.sym2Map ⁻¹' s) := by
    funext s
    ext u v
    simp only [Function.comp_apply, comap_adj, fromEdgeSet_adj, Set.mem_preimage,
      Function.Embedding.sym2Map_apply, Sym2.map_mk, e.injective.ne_iff]
  have hpre : Measurable (fun s : Set (Sym2 W) => e.sym2Map ⁻¹' s) :=
    measurable_set_iff.2 fun i => measurable_set_mem (e.sym2Map i)
  rw [Measure.map_map (measurable_comap e) measurable_fromEdgeSet, hcomp,
    ← Measure.map_map measurable_fromEdgeSet hpre, setBernoulli_map_preimage, hedge]

namespace TauCeti

/-- In Bernoulli bond percolation on `ℤ^d`, the probability that the open cluster of `x` is
infinite is the percolation probability, defined using the cluster of the origin. -/
theorem bondPercolation_real_supp_infinite_eq {d : ℕ} (p : I) (x : Fin d → ℤ) :
    (bondPercolation d p).real {G | (G.connectedComponentMk x).supp.Infinite} =
      percolationProb d p := by
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addRight x
  have he : e 0 = x := zero_add x
  have hG : (latticeGraph d).comap e = latticeGraph d := by
    ext u v
    simp [e, latticeGraph_adj, Pi.add_apply]
  have hmap : (bondPercolation d p).map (SimpleGraph.comap e) = bondPercolation d p := by
    rw [bondPercolation_def]
    calc
      _ = setBer(((latticeGraph d).comap e).edgeSet, p).map fromEdgeSet :=
        map_comap_fromEdgeSet_setBernoulli (latticeGraph d) e.toEmbedding p
      _ = _ := by rw [hG]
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
    (measurableSet_setOf_supp_infinite 0), hmap, ← percolationProb_def]

end TauCeti
