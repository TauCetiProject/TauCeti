/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Data.Set.Card

/-!
# Complete multipartite graphs and disjoint unions of complete graphs

For a map `f : V → ι`, the graph `SimpleGraph.comap f ⊤` is the complete multipartite graph whose
parts are the fibres of `f`: two vertices are adjacent when `f` takes different values on them.
Its complement is the disjoint union of the complete graphs on the fibres. The first part of this
file describes the common neighbours in both graphs and the degrees of the complement. Mathlib's
complete equipartite graph `K_{m × a}`, `SimpleGraph.completeEquipartiteGraph m a`, is the case
`f = Prod.fst` on `Fin m × Fin a`, and its complement `m K_a` is regular of degree `a - 1`.
The adjacency matrix of `K_{m × a}` is the Kronecker product of the adjacency matrix of `K_m` with
the all-ones matrix of size `a`.

The second part is about the graphs `G` whose complement is complete multipartite
(`Gᶜ.IsCompleteMultipartite`), which are the disjoint unions of complete graphs. They are the graphs
with transitive adjacency on distinct vertices, two of their vertices are adjacent exactly when they
are distinct and in the same connected component, and a finite one is determined up to isomorphism
by the sizes of its components.

## Main results

* `TauCeti.commonNeighbors_comap_top`: the common neighbours of `v` and `w` in `comap f ⊤` are
  the vertices outside the parts of `v` and `w`.
* `TauCeti.commonNeighbors_compl_comap_top`: the common neighbours of `v` and `w` in the
  complement are the other vertices of their common part, if they have one.
* `TauCeti.degree_compl_comap_top`: the degree of `v` in the complement is the size of the part
  of `v` minus one.
* `TauCeti.degree_compl_completeEquipartiteGraph`: every vertex of `m K_a` has degree `a - 1`.
* `TauCeti.adjMatrix_completeEquipartiteGraph`: the adjacency matrix of `K_{m × a}` is
  `A(K_m) ⊗ₖ J_a`, with `J_a` the all-ones matrix.
* `SimpleGraph.degree_completeMultipartiteGraph`: in Mathlib's `completeMultipartiteGraph P`, a
  vertex of part `i` has degree `n - |Pᵢ|`, with `n` the number of vertices.
* `SimpleGraph.isCompleteMultipartite_compl_iff`: the complement of `G` is complete multipartite
  exactly when adjacency in `G` is transitive on distinct vertices.
* `SimpleGraph.adj_iff_ne_and_reachable_of_isCompleteMultipartite_compl`: if the complement of `G`
  is complete multipartite, two vertices of `G` are adjacent exactly when they are distinct and
  reachable from each other.
* `SimpleGraph.nonempty_iso_of_isCompleteMultipartite_compl_of_card_component_eq`: two disjoint
  unions of complete graphs, the first of them finite, are isomorphic when a bijection of their
  connected components preserves the sizes.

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

open scoped Kronecker in
/-- The adjacency matrix of `K_{m × a}` is the Kronecker product of the adjacency matrix of the
complete graph `K_m` and the all-ones matrix of size `a`. -/
theorem adjMatrix_completeEquipartiteGraph (R : Type*) [MulZeroOneClass R] (m a : ℕ) :
    (completeEquipartiteGraph m a).adjMatrix R =
      (⊤ : SimpleGraph (Fin m)).adjMatrix R ⊗ₖ Matrix.of fun _ _ ↦ (1 : R) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [adjMatrix_apply]

end TauCeti

namespace SimpleGraph

/-- In the complete multipartite graph with parts `P i`, a vertex `x` of part `x.1` is adjacent
exactly to the vertices outside its own part, so its degree is `n - |P x.1|`, with `n` the
number of vertices. -/
theorem degree_completeMultipartiteGraph {ι : Type*} [Fintype ι] (P : ι → Type*)
    [∀ i, Fintype (P i)] [DecidableRel (completeMultipartiteGraph P).Adj] (x : Σ i, P i) :
    (completeMultipartiteGraph P).degree x =
      Fintype.card (Σ i, P i) - Fintype.card (P x.1) := by
  rw [← ncard_neighborSet, neighborSet_comap, neighborSet_top, Set.preimage_compl,
    ← Set.range_sigmaMk, Set.ncard_compl, Set.ncard_range_of_injective sigma_mk_injective,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-! ### Transitive adjacency -/

variable {V : Type*} {G : SimpleGraph V}

/-- The complement of `G` is complete multipartite exactly when adjacency in `G` is transitive on
distinct vertices: `G` is a disjoint union of complete graphs. -/
theorem isCompleteMultipartite_compl_iff :
    Gᶜ.IsCompleteMultipartite ↔ ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
  have hcompl (u v : V) : ¬Gᶜ.Adj u v ↔ u = v ∨ G.Adj u v := by
    rw [compl_adj]
    tauto
  refine ⟨fun h u v w huv hvw hne ↦ ?_, fun h ↦ ⟨fun u v w huv hvw ↦ ?_⟩⟩
  · exact ((hcompl u w).1 (h.trans u v w ((hcompl u v).2 (.inr huv))
      ((hcompl v w).2 (.inr hvw)))).resolve_left hne
  · rw [hcompl] at huv hvw ⊢
    grind

/-- If the complement of `G` is complete multipartite, then two vertices of `G` are adjacent
exactly when they are distinct and in the same connected component. -/
theorem adj_iff_ne_and_reachable_of_isCompleteMultipartite_compl
    (h : Gᶜ.IsCompleteMultipartite) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ G.Reachable u v := by
  refine ⟨fun huv ↦ ⟨huv.ne, huv.reachable⟩, fun ⟨hne, ⟨p⟩⟩ ↦ ?_⟩
  have key {a b : V} (p : G.Walk a b) : a ≠ b → G.Adj a b := by
    induction p with
    | nil => exact fun h ↦ (h rfl).elim
    | @cons a c b hac _ ih =>
      intro hab
      rcases eq_or_ne c b with rfl | hcb
      · exact hac
      · exact isCompleteMultipartite_compl_iff.1 h hac (ih hcb) hab
  exact key p hne

variable {W : Type*} {H : SimpleGraph W}

/-- Two disjoint unions of complete graphs are isomorphic when their components correspond with
equal sizes. Only the first graph is assumed finite; the second is then finite as well. -/
theorem nonempty_iso_of_isCompleteMultipartite_compl_of_card_component_eq [Finite V]
    (hG : Gᶜ.IsCompleteMultipartite) (hH : Hᶜ.IsCompleteMultipartite)
    (σ : G.ConnectedComponent ≃ H.ConnectedComponent)
    (hσ : ∀ c, Nat.card {w // H.connectedComponentMk w = σ c} =
      Nat.card {v // G.connectedComponentMk v = c}) : Nonempty (G ≃g H) := by
  have hcard (c : H.ConnectedComponent) : Nat.card {v // σ (G.connectedComponentMk v) = c} =
      Nat.card {w // H.connectedComponentMk w = c} := by
    have h := hσ (σ.symm c)
    rw [σ.apply_symm_apply] at h
    rw [h]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ σ.eq_symm_apply.symm)
  -- each component of `H` has as many vertices as a nonempty finite component of `G`
  have hfin (c : H.ConnectedComponent) : Finite {w // H.connectedComponentMk w = c} := by
    obtain ⟨v, hv⟩ := (σ.symm c).nonempty_supp
    rw [ConnectedComponent.mem_supp_iff] at hv
    have : Nonempty {v // σ (G.connectedComponentMk v) = c} :=
      ⟨⟨v, by rw [hv, σ.apply_symm_apply]⟩⟩
    refine Nat.finite_of_card_ne_zero ?_
    rw [← hcard c]
    exact Nat.card_pos.ne'
  -- glue bijections between corresponding components with Mathlib's `Equiv.ofFiberEquiv`
  let φ : V ≃ W := Equiv.ofFiberEquiv fun c ↦ have := hfin c; (Finite.card_eq.1 (hcard c)).some
  have hφ (v : V) : H.connectedComponentMk (φ v) = σ (G.connectedComponentMk v) :=
    Equiv.ofFiberEquiv_map _ v
  refine ⟨⟨φ, fun {u v} ↦ ?_⟩⟩
  rw [adj_iff_ne_and_reachable_of_isCompleteMultipartite_compl hG,
    adj_iff_ne_and_reachable_of_isCompleteMultipartite_compl hH, φ.injective.ne_iff,
    ← ConnectedComponent.eq, ← ConnectedComponent.eq, hφ, hφ, σ.injective.eq_iff]

end SimpleGraph
