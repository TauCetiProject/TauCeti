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
by the sizes of its components. A `d`-regular one has all its components of size `d + 1`, so it is
the complement `m K_(d + 1)` of a complete equipartite graph; dually, a `d`-regular complete
multipartite graph on `n` vertices is the complete equipartite graph `K_(m × (n - d))`.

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
* `SimpleGraph.supp_connectedComponentMk_of_isCompleteMultipartite_compl`: in a disjoint union of
  complete graphs, the component of `v` consists of `v` and its neighbours.
* `SimpleGraph.IsRegularOfDegree.nonempty_iso_compl_completeEquipartiteGraph`: a `d`-regular
  disjoint union of complete graphs on `n` vertices is isomorphic to `m K_(d + 1)` with
  `m = n / (d + 1)`.
* `SimpleGraph.IsRegularOfDegree.nonempty_iso_completeEquipartiteGraph`: a `d`-regular complete
  multipartite graph on `n` vertices is isomorphic to `K_(m × (n - d))` with `m = n / (n - d)`.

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

/-! ### Regular disjoint unions of complete graphs -/

/-- In a disjoint union of complete graphs, the connected component of `v` consists of `v` and
its neighbours. -/
theorem supp_connectedComponentMk_of_isCompleteMultipartite_compl
    (h : Gᶜ.IsCompleteMultipartite) (v : V) :
    (G.connectedComponentMk v).supp = insert v (G.neighborSet v) := by
  ext w
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_insert_iff,
    mem_neighborSet, adj_iff_ne_and_reachable_of_isCompleteMultipartite_compl h]
  grind [Reachable.symm, Reachable.refl]

/-- In a disjoint union of complete graphs, the connected component of `v` has `deg v + 1`
vertices. -/
theorem ncard_supp_connectedComponentMk_of_isCompleteMultipartite_compl
    (h : Gᶜ.IsCompleteMultipartite) (v : V) [Fintype (G.neighborSet v)] :
    (G.connectedComponentMk v).supp.ncard = G.degree v + 1 := by
  rw [supp_connectedComponentMk_of_isCompleteMultipartite_compl h,
    Set.ncard_insert_of_notMem G.notMem_neighborSet_self, ncard_neighborSet]

/-- In a `d`-regular disjoint union of complete graphs, every connected component has `d + 1`
vertices. -/
theorem IsRegularOfDegree.ncard_supp_of_isCompleteMultipartite_compl [LocallyFinite G] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (h : Gᶜ.IsCompleteMultipartite) (c : G.ConnectedComponent) :
    c.supp.ncard = d + 1 := by
  induction c using ConnectedComponent.ind with | _ v => ?_
  rw [ncard_supp_connectedComponentMk_of_isCompleteMultipartite_compl h, hd v]

variable [Fintype V] [DecidableRel G.Adj] {d : ℕ}

/-- In a `d`-regular disjoint union of complete graphs on `n` vertices, the number of connected
components times `d + 1` is `n`. -/
theorem IsRegularOfDegree.card_connectedComponent_mul_of_isCompleteMultipartite_compl
    (hd : G.IsRegularOfDegree d) (h : Gᶜ.IsCompleteMultipartite) :
    Nat.card G.ConnectedComponent * (d + 1) = Fintype.card V := by
  have := Fintype.ofFinite G.ConnectedComponent
  rw [← Nat.card_eq_fintype_card, ← G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card,
    ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun c _ ↦ (hd.ncard_supp_of_isCompleteMultipartite_compl h c).symm

/-- **Regular disjoint unions of complete graphs.** A `d`-regular graph on `n` vertices whose
complement is complete multipartite is isomorphic to the disjoint union `m K_(d + 1)` of
`m = n / (d + 1)` complete graphs on `d + 1` vertices, the complement of `K_(m × (d + 1))`. -/
theorem IsRegularOfDegree.nonempty_iso_compl_completeEquipartiteGraph
    (hd : G.IsRegularOfDegree d) (h : Gᶜ.IsCompleteMultipartite) :
    Nonempty (G ≃g (completeEquipartiteGraph (Fintype.card V / (d + 1)) (d + 1))ᶜ) := by
  set m := Fintype.card V / (d + 1)
  set H := (completeEquipartiteGraph m (d + 1))ᶜ
  have hH : Hᶜ.IsCompleteMultipartite := by
    rw [compl_compl]
    exact completeEquipartiteGraph.isCompleteMultipartite
  have hHd : H.IsRegularOfDegree d := fun v ↦ by
    rw [TauCeti.degree_compl_completeEquipartiteGraph, Nat.add_sub_cancel]
  have hG := hd.card_connectedComponent_mul_of_isCompleteMultipartite_compl h
  have hHc := hHd.card_connectedComponent_mul_of_isCompleteMultipartite_compl hH
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hHc
  have hm : m * (d + 1) = Fintype.card V := Nat.div_mul_cancel (Dvd.intro_left _ hG)
  obtain ⟨σ⟩ := Finite.card_eq.1
    (Nat.eq_of_mul_eq_mul_right d.succ_pos (hG.trans (hm.symm.trans hHc.symm)))
  refine nonempty_iso_of_isCompleteMultipartite_compl_of_card_component_eq h hH σ fun c ↦ ?_
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ((σ c).mem_supp_iff w).symm),
    Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ (c.mem_supp_iff v).symm),
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, hHd.ncard_supp_of_isCompleteMultipartite_compl hH,
    hd.ncard_supp_of_isCompleteMultipartite_compl h]

/-- **Regular complete multipartite graphs.** A `d`-regular complete multipartite graph on `n`
vertices is isomorphic to the complete equipartite graph `K_(m × (n - d))` with `m = n / (n - d)`
parts of `n - d` vertices each. -/
theorem IsRegularOfDegree.nonempty_iso_completeEquipartiteGraph
    (hd : G.IsRegularOfDegree d) (h : G.IsCompleteMultipartite) :
    Nonempty (G ≃g completeEquipartiteGraph (Fintype.card V / (Fintype.card V - d))
      (Fintype.card V - d)) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · rw [Fintype.card_eq_zero, Nat.zero_div, Nat.zero_sub]
    exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {v} ↦ isEmptyElim v⟩⟩
  -- The complement is a `(n - 1 - d)`-regular disjoint union of complete graphs.
  have hdn : d + 1 ≤ Fintype.card V := hd v ▸ G.degree_lt_card_verts v
  have hc : Gᶜᶜ.IsCompleteMultipartite := by rwa [compl_compl]
  obtain ⟨e⟩ := hd.compl.nonempty_iso_compl_completeEquipartiteGraph hc
  rw [show Fintype.card V - 1 - d + 1 = Fintype.card V - d by omega] at e
  have e' := e.compl
  rw [compl_compl, compl_compl] at e'
  exact ⟨e'⟩

end SimpleGraph
