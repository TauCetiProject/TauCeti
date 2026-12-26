/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Topology.Algebra.Module.LinearPMap.Basic
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Closed partial linear maps between Banach spaces

The graph of a closed partial linear map between Banach spaces is a Banach space. This file
records two consequences.

* A closed partial linear map whose domain is the whole source is the entire partial map of a
  continuous linear map
  (`LinearPMap.IsClosed.exists_continuousLinearMap_eq_toPMap_of_domain_eq_top`). Equality retains
  both the original domain and action, so the result applies to spectral integrals and generators.
* If continuous linear maps converge to a closed partial linear map `T` at every point of its
  domain, along a countably generated filter, then they converge uniformly on the compact subsets
  of the graph of `T` (`LinearPMap.IsClosed.tendstoUniformlyOn_of_tendsto_pointwise`). This applies
  to difference quotients approximating a differential operator or the generator of a semigroup.

## References

* The closed graph theorem in `Mathlib.Analysis.Normed.Operator.Banach`.
-/

public noncomputable section

open Filter Topology

namespace LinearPMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable [CompleteSpace E] [CompleteSpace F]

/-- A closed full-domain partial linear map between Banach spaces equals the entire partial
map of a continuous linear map, with its original domain and action. -/
theorem IsClosed.exists_continuousLinearMap_eq_toPMap_of_domain_eq_top {T : E →ₗ.[𝕜] F}
    (hT : T.IsClosed) (h : T.domain = ⊤) :
    ∃ C : E →L[𝕜] F, T = (C : E →ₗ[𝕜] F).toPMap ⊤ := by
  let L : E →ₗ[𝕜] F := T.toLinearMap h
  have heq : T = L.toPMap ⊤ := (T.toLinearMap_toPMap_top h).symm
  have hgraph : L.graph = T.graph := T.graph_toLinearMap h
  have hclosed : _root_.IsClosed (L.graph : Set (E × F)) := by
    rw [hgraph]
    exact hT
  refine ⟨ContinuousLinearMap.ofIsClosedGraph hclosed, ?_⟩
  rw [ContinuousLinearMap.coe_ofIsClosedGraph]
  exact heq

/-- **Pointwise approximation of a closed operator is uniform on compact subsets of its graph.**
Let `T` be a closed partial linear map between Banach spaces and let the continuous linear maps
`B i` satisfy `B i x → T x` for every `x` in the domain of `T`, along a countably generated filter.
Then `B i x → T x` uniformly for `(x, T x)` in a compact subset `K` of the graph of `T`. -/
theorem IsClosed.tendstoUniformlyOn_of_tendsto_pointwise {T : E →ₗ.[𝕜] F} (hT : T.IsClosed)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {B : ι → E →L[𝕜] F}
    (hB : ∀ x : T.domain, Tendsto (fun i ↦ B i x) l (𝓝 (T x))) {K : Set (E × F)}
    (hK : IsCompact K) (hKT : K ⊆ T.graph) :
    TendstoUniformlyOn (fun i p ↦ B i p.1) Prod.snd l K := by
  -- On the graph, a Banach space, the maps `(x, T x) ↦ B i x` converge pointwise to the second
  -- projection.
  have : CompleteSpace T.graph := hT.isComplete.completeSpace_coe
  have h := ContinuousLinearMap.tendstoUniformlyOn_of_tendsto_pointwise (l := l)
    (A := fun i ↦ (B i ∘L .fst 𝕜 E F) ∘L T.graph.subtypeL) (f := fun p ↦ (p : E × F).2)
    (fun p ↦ ?_) (hT.isClosedEmbedding_subtypeVal.isCompact_preimage hK)
  · intro u hu
    filter_upwards [h u hu] with i hi p hp using hi ⟨p, hKT hp⟩ hp
  · obtain ⟨x, hx, hTx⟩ := T.mem_graph_iff.1 p.property
    simpa [← hx, ← hTx] using hB x

end LinearPMap
