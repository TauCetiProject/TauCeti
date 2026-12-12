/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Data.Set.Card

/-!
# Common neighbours in complete multipartite graphs

For a map `f : V → ι`, the graph `SimpleGraph.comap f ⊤` is the complete multipartite graph whose
parts are the fibres of `f`: two vertices are adjacent when `f` takes different values on them.
Its complement is the disjoint union of the complete graphs on the fibres. This file describes
the common neighbours in both graphs and the degrees of the complement. Mathlib's complete
equipartite graph `K_{m × a}`, `SimpleGraph.completeEquipartiteGraph m a`, is the case
`f = Prod.fst` on `Fin m × Fin a`, and its complement `m K_a` is regular of degree `a - 1`.

## Main results

* `TauCeti.commonNeighbors_comap_top`: the common neighbours of `v` and `w` in `comap f ⊤` are
  the vertices outside the parts of `v` and `w`.
* `TauCeti.commonNeighbors_compl_comap_top`: the common neighbours of `v` and `w` in the
  complement are the other vertices of their common part, if they have one.
* `TauCeti.degree_compl_comap_top`: the degree of `v` in the complement is the size of the part
  of `v` minus one.
* `TauCeti.degree_compl_completeEquipartiteGraph`: every vertex of `m K_a` has degree `a - 1`.
* `SimpleGraph.degree_completeMultipartiteGraph`: in Mathlib's `completeMultipartiteGraph P`, a
  vertex of part `i` has degree `n - |Pᵢ|`, with `n` the number of vertices.

The degree formula for `completeMultipartiteGraph` is adapted from
`ASGT/GraphSpectra/Families.lean` (`degree_completeMultipartiteGraph`) of B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

namespace TauCeti

open SimpleGraph

variable {V ι : Type*} (f : V → ι)

/-- In the complete multipartite graph `comap f ⊤`, the common neighbours of `v` and `w` are the
vertices whose part is neither the part of `v` nor the part of `w`. -/
theorem commonNeighbors_comap_top (v w : V) :
    (SimpleGraph.comap f ⊤).commonNeighbors v w = f ⁻¹' {f v, f w}ᶜ := by
  rw [commonNeighbors_comap, commonNeighbors_top_eq, ← Set.compl_eq_univ_sdiff]

/-- In the complement of the complete multipartite graph `comap f ⊤`, the common neighbours of
`v` and `w` are the vertices other than `v` and `w` that lie in the part of `v` and in the part
of `w`. This set is empty when the two parts differ. -/
theorem commonNeighbors_compl_comap_top (v w : V) :
    (SimpleGraph.comap f ⊤)ᶜ.commonNeighbors v w = f ⁻¹' ({f v} ∩ {f w}) \ {v, w} := by
  ext u
  grind [mem_commonNeighbors, compl_adj, comap_adj, top_adj]

/-- In the complement of the complete multipartite graph `comap f ⊤`, the degree of `v` is the
size of the part of `v` minus one. -/
theorem degree_compl_comap_top (v : V) [Fintype ((SimpleGraph.comap f ⊤)ᶜ.neighborSet v)] :
    (SimpleGraph.comap f ⊤)ᶜ.degree v = (f ⁻¹' {f v}).ncard - 1 := by
  have h := commonNeighbors_compl_comap_top f v v
  rw [commonNeighbors_eq, Set.inter_self, Set.inter_self, Set.pair_eq_singleton] at h
  rw [← ncard_neighborSet, h, Set.ncard_sdiff_singleton_of_mem (by simp)]

/-- Every vertex of the complement `m K_a` of `K_{m × a}` has degree `a - 1`. -/
@[simp]
theorem degree_compl_completeEquipartiteGraph {m a : ℕ} (v : Fin m × Fin a) :
    (completeEquipartiteGraph m a)ᶜ.degree v = a - 1 := by
  rw [degree_compl_comap_top, Set.ncard_preimage_fst]
  simp

end TauCeti

namespace SimpleGraph

/-- In the complete multipartite graph with parts `P i`, a vertex `x` of part `x.1` is adjacent
exactly to the vertices outside its own part, so its degree is `n - |P x.1|`, with `n` the
number of vertices. -/
theorem degree_completeMultipartiteGraph {ι : Type*} [Fintype ι] (P : ι → Type*)
    [∀ i, Fintype (P i)] [DecidableRel (completeMultipartiteGraph P).Adj] (x : Σ i, P i) :
    (completeMultipartiteGraph P).degree x =
      Fintype.card (Σ i, P i) - Fintype.card (P x.1) := by
  classical
  have h : (completeMultipartiteGraph P).neighborFinset x =
      (Finset.univ.map (Function.Embedding.sigmaMk x.1))ᶜ := by
    ext ⟨i, a⟩
    simp only [mem_neighborFinset, comap_adj, top_adj, Finset.mem_compl,
      Finset.mem_map, Finset.mem_univ, Function.Embedding.sigmaMk_apply, true_and]
    constructor
    · rintro hne ⟨b, hb⟩
      exact hne (congrArg Sigma.fst hb)
    · rintro hne rfl
      exact hne ⟨a, rfl⟩
  rw [← card_neighborFinset_eq_degree, h, Finset.card_compl, Finset.card_map, Finset.card_univ]

end SimpleGraph
