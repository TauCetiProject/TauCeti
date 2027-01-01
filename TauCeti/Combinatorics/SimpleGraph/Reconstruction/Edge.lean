/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Star
import TauCeti.Combinatorics.SimpleGraph.Copy
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Data.Set.Card

/-!
# Edge reconstruction and Kelly's lemma for edges

Two graphs `G` and `H` on the same vertex type are *edge-hypomorphic* when some bijection `θ` from
the edges of `G` onto the edges of `H` makes every edge-deleted subgraph `G.deleteEdges {e}`
isomorphic to `H.deleteEdges {θ e}`; that is, the multisets of isomorphism classes of their
edge-deleted subgraphs agree. A graph is *edge-reconstructible* when every graph edge-hypomorphic
to it is isomorphic to it. Deleting an edge keeps every vertex, so both graphs live on the same
vertex type and isolated vertices are seen by every edge-deleted subgraph.

A copy of a graph `F` in `G` has as many edges as `F`, and it survives in `G.deleteEdges {e}`
exactly when `e` is not one of them. Summing over the edges of `G`, the copies of `F` in the
edge-deleted subgraphs of `G` number `e(G) - e(F)` times the copies of `F` in `G`, for labelled
copies (injective homomorphisms, `SimpleGraph.labelledCopyCount`) and unlabelled ones (subgraphs
isomorphic to `F`, `SimpleGraph.copyCount`) alike. The identity needs no hypothesis: when
`e(F) ≥ e(G)` both sides vanish. It is the counting identity behind *Kelly's lemma for edges*:
edge-hypomorphic graphs have isomorphic edge-deleted subgraphs, matched by `θ`, so the sums agree
and they contain equally many copies of every graph with fewer edges.

Edge hypomorphism is invariant under isomorphisms of both graphs, even between graphs on different
vertex types: an isomorphism relabels the edge bijection and the edge-deleted subgraphs
(`SimpleGraph.Iso.deleteEdges`). Hence isomorphic graphs are edge-hypomorphic, so an
edge-reconstructible graph is edge-hypomorphic to exactly the graphs isomorphic to it, and
edge-reconstructibility is a property of the isomorphism class of a graph.

Edge-hypomorphic graphs have equally many edges. Any two graphs on the same vertex type with one
edge each are isomorphic (`SimpleGraph.nonempty_iso_of_ncard_edgeSet_eq_one`), so graphs with at
most one edge are edge-reconstructible, and any two graphs with two edges each are edge-hypomorphic.
In particular the path `0 - 1 - 2` together with the isolated vertex `3`, and the two disjoint edges
`01` and `23`, are edge-hypomorphic graphs on `Fin 4` that are not isomorphic, so the first is not
edge-reconstructible. With three edges, the star with centre `a` and leaves `b, c, d` and the
triangle on `b, c, d` are edge-hypomorphic, since deleting any edge from either leaves two edges
at a common vertex, but not isomorphic, since the star has no triangle. So on every vertex type
with at least four vertices neither is edge-reconstructible: some lower bound on the number of
edges is needed for edge reconstruction, and three edges are not enough.

## Main definitions

* `SimpleGraph.IsEdgeHypomorphic G H`: some bijection `θ` from the edges of `G` onto those of `H`
  makes `G.deleteEdges {e}` and `H.deleteEdges {θ e}` isomorphic for every edge `e` of `G`.
* `SimpleGraph.IsEdgeReconstructible G`: every graph edge-hypomorphic to `G` is isomorphic to `G`.

## Main results

* `SimpleGraph.isEdgeHypomorphic_congr`: edge hypomorphism is invariant under isomorphisms of
  both graphs, and `SimpleGraph.Iso.isEdgeReconstructible_iff`: edge-reconstructibility is
  invariant under isomorphism.
* `SimpleGraph.Iso.isEdgeHypomorphic`: isomorphic graphs are edge-hypomorphic, and
  `SimpleGraph.IsEdgeReconstructible.isEdgeHypomorphic_iff`: a graph `H` is edge-hypomorphic to an
  edge-reconstructible graph `G` exactly when it is isomorphic to `G`.
* `SimpleGraph.sum_labelledCopyCount_deleteEdges` and `SimpleGraph.sum_copyCount_deleteEdges`:
  the sum over the edges `e` of `G` of the copies of `F` in `G.deleteEdges {e}` is
  `(e(G) - e(F))` times the copies of `F` in `G`.
* `SimpleGraph.IsEdgeHypomorphic.labelledCopyCount_eq` and
  `SimpleGraph.IsEdgeHypomorphic.copyCount_eq`: **Kelly's lemma for edges**, edge-hypomorphic graphs
  contain equally many copies of every graph with fewer edges.
* `SimpleGraph.IsEdgeHypomorphic.ncard_edgeSet_eq`: edge-hypomorphic graphs have equally many
  edges.
* `SimpleGraph.isEdgeReconstructible_bot` and
  `SimpleGraph.isEdgeReconstructible_of_ncard_edgeSet_eq_one`: graphs with no edge and with one
  edge are edge-reconstructible.
* `SimpleGraph.isEdgeHypomorphic_top_iff` and `SimpleGraph.isEdgeReconstructible_top`: on any
  vertex type, the only graph edge-hypomorphic to the complete graph is the complete graph, so
  complete graphs are edge-reconstructible.
* `SimpleGraph.isEdgeHypomorphic_of_forall_nonempty_iso`: graphs with equally many edges, finitely
  many, are edge-hypomorphic when every edge-deleted subgraph of the one is isomorphic to every
  edge-deleted subgraph of the other.
* `SimpleGraph.isEdgeHypomorphic_of_ncard_edgeSet_eq_two`: any two graphs with two edges each are
  edge-hypomorphic, and `SimpleGraph.not_isEdgeReconstructible_fromEdgeSet_fin_four`: the path on
  three vertices together with an isolated vertex is not edge-reconstructible.
* `SimpleGraph.isEdgeHypomorphic_fromEdgeSet_star_triangle` and
  `SimpleGraph.isEmpty_iso_fromEdgeSet_star_triangle`: the star with three edges and the triangle
  are edge-hypomorphic and not isomorphic, so neither is edge-reconstructible
  (`SimpleGraph.not_isEdgeReconstructible_fromEdgeSet_star`,
  `SimpleGraph.not_isEdgeReconstructible_fromEdgeSet_triangle`).

## References

* J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer, 2008,
  §2.7, Lemma 2.24 and Exercise 2.7.13(a).
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*}

/-! ### Edge hypomorphism and edge reconstructibility -/

section Definitions

variable {G H K : SimpleGraph V}

/-- Two graphs `G` and `H` on the same vertex type are *edge-hypomorphic* when some map
`θ : Sym2 V → Sym2 V` is a bijection from the edges of `G` onto the edges of `H` such that, for
every edge `e` of `G`, deleting `e` from `G` and `θ e` from `H` leaves isomorphic graphs. -/
def IsEdgeHypomorphic (G H : SimpleGraph V) : Prop :=
  ∃ θ : Sym2 V → Sym2 V, Set.BijOn θ G.edgeSet H.edgeSet ∧
    ∀ e ∈ G.edgeSet, Nonempty (G.deleteEdges {e} ≃g H.deleteEdges {θ e})

/-- A graph is *edge-reconstructible* when every graph on the same vertex type that is
edge-hypomorphic to it is isomorphic to it. -/
def IsEdgeReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, G.IsEdgeHypomorphic H → Nonempty (G ≃g H)

theorem isEdgeHypomorphic_iff : G.IsEdgeHypomorphic H ↔
    ∃ θ : Sym2 V → Sym2 V, Set.BijOn θ G.edgeSet H.edgeSet ∧
      ∀ e ∈ G.edgeSet, Nonempty (G.deleteEdges {e} ≃g H.deleteEdges {θ e}) :=
  Iff.rfl

theorem isEdgeReconstructible_iff :
    G.IsEdgeReconstructible ↔ ∀ H : SimpleGraph V, G.IsEdgeHypomorphic H → Nonempty (G ≃g H) :=
  Iff.rfl

/-- An edge-reconstructible graph is isomorphic to every graph edge-hypomorphic to it. -/
theorem IsEdgeReconstructible.nonempty_iso (hG : G.IsEdgeReconstructible)
    (h : G.IsEdgeHypomorphic H) : Nonempty (G ≃g H) :=
  hG H h

@[refl]
theorem IsEdgeHypomorphic.refl (G : SimpleGraph V) : G.IsEdgeHypomorphic G :=
  ⟨id, Set.bijOn_id _, fun _ _ => ⟨Iso.refl⟩⟩

theorem IsEdgeHypomorphic.rfl : G.IsEdgeHypomorphic G :=
  IsEdgeHypomorphic.refl G

@[symm]
theorem IsEdgeHypomorphic.symm (h : G.IsEdgeHypomorphic H) : H.IsEdgeHypomorphic G := by
  obtain ⟨θ, hθ, hiso⟩ := h
  cases isEmpty_or_nonempty (Sym2 V)
  · exact ⟨θ, by simp [Set.eq_empty_of_isEmpty], fun e => isEmptyElim e⟩
  -- Otherwise `Function.invFunOn θ G.edgeSet` inverts `θ` from the edges of `H` to those of `G`.
  have hinv := hθ.invOn_invFunOn
  refine ⟨Function.invFunOn θ G.edgeSet, hθ.symm hinv.symm, fun e' he' => ?_⟩
  obtain ⟨i⟩ := hiso _ ((hθ.symm hinv.symm).mapsTo he')
  rw [hinv.2 he'] at i
  exact ⟨i.symm⟩

theorem isEdgeHypomorphic_comm : G.IsEdgeHypomorphic H ↔ H.IsEdgeHypomorphic G :=
  ⟨IsEdgeHypomorphic.symm, IsEdgeHypomorphic.symm⟩

@[trans]
theorem IsEdgeHypomorphic.trans (hGH : G.IsEdgeHypomorphic H) (hHK : H.IsEdgeHypomorphic K) :
    G.IsEdgeHypomorphic K := by
  obtain ⟨θ, hθ, hGH⟩ := hGH
  obtain ⟨ψ, hψ, hHK⟩ := hHK
  refine ⟨ψ ∘ θ, hψ.comp hθ, fun e he => ?_⟩
  obtain ⟨i⟩ := hGH e he
  obtain ⟨j⟩ := hHK (θ e) (hθ.mapsTo he)
  exact ⟨i.trans j⟩

/-- Edge hypomorphism transfers along isomorphisms `φ : G ≃g G'` and `ψ : H ≃g H'`: the edge
bijection `θ` becomes `Sym2.map ψ ∘ θ ∘ Sym2.map φ.symm`. -/
private theorem IsEdgeHypomorphic.of_iso {G' H' : SimpleGraph W} (h : G.IsEdgeHypomorphic H)
    (φ : G ≃g G') (ψ : H ≃g H') : G'.IsEdgeHypomorphic H' := by
  obtain ⟨θ, hθ, hiso⟩ := h
  refine ⟨Sym2.map ψ ∘ θ ∘ Sym2.map φ.symm,
    ψ.bijOn_edgeSet.comp (hθ.comp φ.symm.bijOn_edgeSet), fun e he => ?_⟩
  obtain ⟨i⟩ := hiso _ (φ.symm.bijOn_edgeSet.mapsTo he)
  -- Deleting `e` from `G'` is deleting its preimage from `G`, relabelled by `φ`; likewise for `ψ`.
  have j := φ.symm.deleteEdges {e}
  have k := ψ.deleteEdges {θ (Sym2.map φ.symm e)}
  rw [Set.image_singleton] at j k
  exact ⟨j.trans (i.trans k)⟩

/-- Edge hypomorphism is invariant under isomorphisms of both graphs: for `G ≃g G'` and
`H ≃g H'`, with `G` and `H` on one vertex type and `G'` and `H'` on another, `G` and `H` are
edge-hypomorphic exactly when `G'` and `H'` are. -/
theorem isEdgeHypomorphic_congr {G' H' : SimpleGraph W} (φ : G ≃g G') (ψ : H ≃g H') :
    G.IsEdgeHypomorphic H ↔ G'.IsEdgeHypomorphic H' :=
  ⟨fun h => h.of_iso φ ψ, fun h => h.of_iso φ.symm ψ.symm⟩

/-- Isomorphic graphs are edge-hypomorphic: an isomorphism `i` carries each edge `e` to the edge
`Sym2.map i e`, and restricts to an isomorphism between the graphs with these edges deleted. -/
theorem Iso.isEdgeHypomorphic (i : G ≃g H) : G.IsEdgeHypomorphic H :=
  (isEdgeHypomorphic_congr .refl i).1 .rfl

/-- Edge-reconstructibility transfers along an isomorphism `φ : G ≃g G'`: a graph `H'`
edge-hypomorphic to `G'` pulls back along `φ` to a graph edge-hypomorphic to `G`. -/
private theorem IsEdgeReconstructible.of_iso {G' : SimpleGraph W} (hG : G.IsEdgeReconstructible)
    (φ : G ≃g G') : G'.IsEdgeReconstructible := isEdgeReconstructible_iff.2 fun H' h =>
  (hG.nonempty_iso ((isEdgeHypomorphic_congr φ (Iso.comap φ.toEquiv H')).2 h)).map fun i =>
    φ.symm.trans (i.trans (Iso.comap φ.toEquiv H'))

/-- Edge-reconstructibility is invariant under isomorphism, also between graphs on different
vertex types: it is a property of the isomorphism class of a graph. -/
theorem Iso.isEdgeReconstructible_iff {G' : SimpleGraph W} (φ : G ≃g G') :
    G.IsEdgeReconstructible ↔ G'.IsEdgeReconstructible :=
  ⟨fun hG => hG.of_iso φ, fun hG' => hG'.of_iso φ.symm⟩

/-- A graph is edge-hypomorphic to an edge-reconstructible graph `G` exactly when it is isomorphic
to `G`. -/
theorem IsEdgeReconstructible.isEdgeHypomorphic_iff (hG : G.IsEdgeReconstructible) :
    G.IsEdgeHypomorphic H ↔ Nonempty (G ≃g H) :=
  ⟨hG H, fun ⟨i⟩ => i.isEdgeHypomorphic⟩

/-- Edge-hypomorphic graphs have equally many edges. -/
theorem IsEdgeHypomorphic.ncard_edgeSet_eq (h : G.IsEdgeHypomorphic H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  obtain ⟨θ, hθ, -⟩ := h
  exact hθ.ncard_eq

/-- The only graph edge-hypomorphic to the edgeless graph is the edgeless graph. -/
@[simp]
theorem isEdgeHypomorphic_bot_iff : (⊥ : SimpleGraph V).IsEdgeHypomorphic H ↔ H = ⊥ := by
  refine ⟨fun ⟨θ, hθ, _⟩ => ?_, fun h => h ▸ .rfl⟩
  rw [← edgeSet_eq_empty, ← hθ.image_eq, edgeSet_bot, Set.image_empty]

/-- The edgeless graph is edge-reconstructible. -/
theorem isEdgeReconstructible_bot : (⊥ : SimpleGraph V).IsEdgeReconstructible :=
  fun _ h => isEdgeHypomorphic_bot_iff.1 h ▸ ⟨Iso.refl⟩

/-- On any vertex type, finite or not, the only graph edge-hypomorphic to the complete graph is the
complete graph. -/
@[simp]
theorem isEdgeHypomorphic_top_iff : (⊤ : SimpleGraph V).IsEdgeHypomorphic H ↔ H = ⊤ := by
  refine ⟨fun ⟨θ, hθ, hiso⟩ => ?_, fun h => h ▸ .rfl⟩
  -- A non-edge `s(u, w)` of `H` and the deleted edge `θ s(u, w)` would be two distinct non-edges of
  -- `H` minus that edge, while `⊤` minus `s(u, w)` has only one.
  refine eq_top_iff.2 fun u w huw => by_contra fun hH => ?_
  have he : s(u, w) ∈ (⊤ : SimpleGraph V).edgeSet := huw
  have hmem : θ s(u, w) ∈ H.edgeSet := hθ.mapsTo he
  obtain ⟨φ⟩ := hiso _ he
  generalize θ s(u, w) = f at hmem φ
  induction f using Sym2.ind with | mk a b => ?_
  -- In `⊤` with the edge `s(u, w)` deleted, `s(u, w)` is the only pair of distinct non-adjacent
  -- vertices, so `φ` pulls both `s(a, b)` and `s(u, w)` back to it.
  have key (x y : V) (hxy : x ≠ y) (hadj : ¬(H.deleteEdges {s(a, b)}).Adj x y) :
      s(φ.symm x, φ.symm y) = s(u, w) := by
    by_contra hne
    exact hadj (φ.symm.map_adj_iff.1 ((deleteEdges_adj ..).2
      ⟨(top_adj ..).2 (φ.symm.injective.ne hxy), by simpa using hne⟩))
  have h := (key a b (H.ne_of_adj hmem) (by simp)).trans
    (key u w huw.ne (by simp [deleteEdges_adj, hH])).symm
  rw [← Sym2.map_mk, ← Sym2.map_mk] at h
  rw [Sym2.map.injective φ.symm.injective h] at hmem
  exact hH hmem

/-- The complete graph on any vertex type, finite or not, is edge-reconstructible. -/
theorem isEdgeReconstructible_top : (⊤ : SimpleGraph V).IsEdgeReconstructible :=
  fun _ h => isEdgeHypomorphic_top_iff.1 h ▸ ⟨Iso.refl⟩

/-- Two graphs with equally many edges, finitely many, are edge-hypomorphic as soon as every
edge-deleted subgraph of the one is isomorphic to every edge-deleted subgraph of the other: any
bijection between the edge sets then matches the edge-deleted subgraphs. -/
theorem isEdgeHypomorphic_of_forall_nonempty_iso (hG : G.edgeSet.Finite)
    (hcard : G.edgeSet.encard = H.edgeSet.encard)
    (h : ∀ e ∈ G.edgeSet, ∀ f ∈ H.edgeSet, Nonempty (G.deleteEdges {e} ≃g H.deleteEdges {f})) :
    G.IsEdgeHypomorphic H := by
  -- The empty case only supplies the `Nonempty (Sym2 V)` argument of `exists_bijOn_of_encard_eq`.
  cases isEmpty_or_nonempty (Sym2 V)
  · exact ⟨id, by simp [Set.eq_empty_of_isEmpty], fun e => isEmptyElim e⟩
  obtain ⟨θ, hθ⟩ := hG.exists_bijOn_of_encard_eq hcard
  exact ⟨θ, hθ, fun e he => h e he _ (hθ.mapsTo he)⟩

end Definitions

/-! ### Graphs with one and with two edges -/

section FewEdges

variable {G H : SimpleGraph V}

/-- A graph with exactly one edge is edge-reconstructible: a graph edge-hypomorphic to it also has
exactly one edge. -/
theorem isEdgeReconstructible_of_ncard_edgeSet_eq_one (hG : G.edgeSet.ncard = 1) :
    G.IsEdgeReconstructible :=
  fun _ h => nonempty_iso_of_ncard_edgeSet_eq_one hG (h.ncard_edgeSet_eq ▸ hG)

/-- Deleting one of the two edges of a graph with exactly two edges leaves exactly one edge. -/
private theorem ncard_edgeSet_deleteEdges_singleton_of_ncard_eq_two (hG : G.edgeSet.ncard = 2)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (G.deleteEdges {e}).edgeSet.ncard = 1 := by
  rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he, hG]

/-- Any two graphs on the same vertex type with exactly two edges each are edge-hypomorphic: each
edge-deleted subgraph has exactly one edge. -/
theorem isEdgeHypomorphic_of_ncard_edgeSet_eq_two (hG : G.edgeSet.ncard = 2)
    (hH : H.edgeSet.ncard = 2) : G.IsEdgeHypomorphic H := by
  have hGfin := Set.finite_of_ncard_ne_zero (hG ▸ two_ne_zero)
  have hHfin := Set.finite_of_ncard_ne_zero (hH ▸ two_ne_zero)
  refine isEdgeHypomorphic_of_forall_nonempty_iso hGfin ?_ fun e he f hf =>
    nonempty_iso_of_ncard_edgeSet_eq_one (ncard_edgeSet_deleteEdges_singleton_of_ncard_eq_two hG he)
      (ncard_edgeSet_deleteEdges_singleton_of_ncard_eq_two hH hf)
  rw [← hGfin.cast_ncard_eq, ← hHfin.cast_ncard_eq, hG, hH]

/-- The path `0 - 1 - 2` together with the isolated vertex `3` is not edge-reconstructible: it is
edge-hypomorphic to the two disjoint edges `01` and `23`, which has no vertex of degree two. -/
theorem not_isEdgeReconstructible_fromEdgeSet_fin_four :
    ¬(fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 4)).IsEdgeReconstructible := by
  intro h
  -- A graph built from two distinct non-diagonal pairs has exactly two edges.
  have hcard {e f : Sym2 (Fin 4)} (he : ¬e.IsDiag) (hf : ¬f.IsDiag) (hef : e ≠ f) :
      (fromEdgeSet {e, f}).edgeSet.ncard = 2 := by
    rw [edgeSet_fromEdgeSet_of_forall_not_isDiag (by rintro x (rfl | rfl); exacts [he, hf]),
      Set.ncard_pair hef]
  set K : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(2, 3)} with hK
  obtain ⟨σ⟩ := h K <| isEdgeHypomorphic_of_ncard_edgeSet_eq_two
    (hcard (by decide) (by decide) (by decide)) (hcard (by decide) (by decide) (by decide))
  have h01 : K.Adj (σ 0) (σ 1) := σ.map_adj_iff.2 (by simp [fromEdgeSet_adj])
  have h21 : K.Adj (σ 2) (σ 1) := σ.map_adj_iff.2 (by simp [fromEdgeSet_adj])
  -- Every vertex of the two disjoint edges has at most one neighbour, so `σ 0 = σ 2`.
  have hnbr : ∀ x y z : Fin 4, K.Adj x y → K.Adj z y → x = z := by
    simp only [hK, fromEdgeSet_adj]
    decide
  exact σ.injective.ne (by decide : (0 : Fin 4) ≠ 2) (hnbr _ _ _ h01 h21)

end FewEdges

/-! ### The star with three edges and the triangle -/

section ThreeEdges

variable {a b c d : V}

/-- Deleting any edge from a graph with three distinct edges, any two of which share a vertex,
leaves two edges `xy` and `xz` with `y ≠ z`. -/
private theorem exists_edgeSet_deleteEdges_eq_pair {G : SimpleGraph V} {e₁ e₂ e₃ : Sym2 V}
    (hG : G.edgeSet = {e₁, e₂, e₃}) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (s₁₂ : ∃ v, v ∈ e₁ ∧ v ∈ e₂) (s₁₃ : ∃ v, v ∈ e₁ ∧ v ∈ e₃) (s₂₃ : ∃ v, v ∈ e₂ ∧ v ∈ e₃)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ x y z, y ≠ z ∧ (G.deleteEdges {e}).edgeSet = {s(x, y), s(x, z)} := by
  -- Two distinct edges at a common vertex `v` are `vy` and `vz` with `y ≠ z`.
  have key {f g : Sym2 V} (hfg : f ≠ g) (hs : ∃ v, v ∈ f ∧ v ∈ g)
      (hdel : (G.deleteEdges {e}).edgeSet = {f, g}) :
      ∃ x y z, y ≠ z ∧ (G.deleteEdges {e}).edgeSet = {s(x, y), s(x, z)} := by
    obtain ⟨v, hf, hg⟩ := hs
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hf
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hg
    exact ⟨v, y, z, fun h => hfg (h ▸ rfl), hdel⟩
  rw [hG] at he
  rcases he with rfl | rfl | rfl
  · exact key h₂₃ s₂₃ (by
      rw [edgeSet_deleteEdges, hG]; ext
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind)
  · exact key h₁₃ s₁₃ (by
      rw [edgeSet_deleteEdges, hG]; ext
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind)
  · exact key h₁₂ s₁₂ (by
      rw [edgeSet_deleteEdges, hG]; ext
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind)

/-- The star with centre `a` and leaves `b, c, d` and the triangle on `b, c, d`, both on the same
vertex type, are edge-hypomorphic: deleting any edge from either leaves two edges at a common
vertex, and any two such graphs are isomorphic. -/
theorem isEdgeHypomorphic_fromEdgeSet_star_triangle (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (fromEdgeSet {s(a, b), s(a, c), s(a, d)}).IsEdgeHypomorphic
      (fromEdgeSet {s(b, c), s(b, d), s(c, d)}) := by
  -- Neither set of pairs contains a loop, so each is the edge set of its graph.
  have hS : (fromEdgeSet {s(a, b), s(a, c), s(a, d)} : SimpleGraph V).edgeSet =
      {s(a, b), s(a, c), s(a, d)} :=
    edgeSet_fromEdgeSet_of_forall_not_isDiag <| by rintro e (rfl | rfl | rfl) <;> simpa
  have hT : (fromEdgeSet {s(b, c), s(b, d), s(c, d)} : SimpleGraph V).edgeSet =
      {s(b, c), s(b, d), s(c, d)} :=
    edgeSet_fromEdgeSet_of_forall_not_isDiag <| by rintro e (rfl | rfl | rfl) <;> simpa
  -- The three edges of either graph are distinct, and any two of them share a vertex.
  have hS₁₂ : s(a, b) ≠ s(a, c) := mt Sym2.congr_right.1 hbc
  have hS₁₃ : s(a, b) ≠ s(a, d) := mt Sym2.congr_right.1 hbd
  have hS₂₃ : s(a, c) ≠ s(a, d) := mt Sym2.congr_right.1 hcd
  have hT₁₂ : s(b, c) ≠ s(b, d) := mt Sym2.congr_right.1 hcd
  have hT₁₃ : s(b, c) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; grind
  have hT₂₃ : s(b, d) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; grind
  refine isEdgeHypomorphic_of_forall_nonempty_iso (by rw [hS]; exact Set.toFinite _) ?_
    fun e he f hf => ?_
  · -- Both graphs have three edges.
    rw [hS, hT, Set.encard_eq_three.2 ⟨_, _, _, hS₁₂, hS₁₃, hS₂₃, rfl⟩,
      Set.encard_eq_three.2 ⟨_, _, _, hT₁₂, hT₁₃, hT₂₃, rfl⟩]
  · obtain ⟨x, y, z, hyz, hxyz⟩ := exists_edgeSet_deleteEdges_eq_pair hS hS₁₂ hS₁₃ hS₂₃
      ⟨a, by simp, by simp⟩ ⟨a, by simp, by simp⟩ ⟨a, by simp, by simp⟩ he
    obtain ⟨x', y', z', hyz', hxyz'⟩ := exists_edgeSet_deleteEdges_eq_pair hT hT₁₂ hT₁₃ hT₂₃
      ⟨b, by simp, by simp⟩ ⟨c, by simp, by simp⟩ ⟨d, by simp, by simp⟩ hf
    exact nonempty_iso_of_edgeSet_eq_pair hyz hyz' hxyz hxyz'

/-- The star with centre `a` and leaves `b, c, d` is not isomorphic to the triangle on `b, c, d`:
every edge of the star contains `a`, so the star has no triangle. -/
theorem isEmpty_iso_fromEdgeSet_star_triangle (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsEmpty (fromEdgeSet {s(a, b), s(a, c), s(a, d)} ≃g
      fromEdgeSet {s(b, c), s(b, d), s(c, d)}) := by
  classical
  refine ⟨fun σ => ?_⟩
  -- The star lies inside Mathlib's star graph centred at `a`, which is triangle-free.
  have hfree : (fromEdgeSet {s(a, b), s(a, c), s(a, d)} : SimpleGraph V).CliqueFree 3 :=
    (cliqueFree_starGraph_three a).anti fun x y h => by
      simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
      simp only [starGraph_adj]
      grind
  refine hfree.anti_isContained σ.symm.isContained {b, c, d} ?_
  simp [is3Clique_triple_iff, hbc, hbd, hcd]

/-- On a vertex type with at least four vertices, the star with centre `a` and leaves `b, c, d`,
a graph with three edges, is not edge-reconstructible: it is edge-hypomorphic to the triangle on
`b, c, d` but not isomorphic to it. -/
theorem not_isEdgeReconstructible_fromEdgeSet_star (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬(fromEdgeSet {s(a, b), s(a, c), s(a, d)}).IsEdgeReconstructible := fun h =>
  (isEmpty_iso_fromEdgeSet_star_triangle hbc hbd hcd).false
    (h _ (isEdgeHypomorphic_fromEdgeSet_star_triangle hab hac had hbc hbd hcd)).some

/-- On a vertex type with a vertex `a` outside the triangle on `b, c, d`, that triangle, a graph
with three edges, is not edge-reconstructible: it is edge-hypomorphic to the star with centre `a`
and leaves `b, c, d` but not isomorphic to it. -/
theorem not_isEdgeReconstructible_fromEdgeSet_triangle (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬(fromEdgeSet {s(b, c), s(b, d), s(c, d)}).IsEdgeReconstructible := fun h =>
  (isEmpty_iso_fromEdgeSet_star_triangle hbc hbd hcd).false
    (h _ (isEdgeHypomorphic_fromEdgeSet_star_triangle hab hac had hbc hbd hcd).symm).some.symm

end ThreeEdges

/-! ### Kelly's lemma for edges -/

section Kelly

variable [Fintype V] (G : SimpleGraph V) (F : SimpleGraph W)

/-- The counting identity behind Kelly's lemma for edges, for labelled copies: summed over the
edges `e` of `G`, the labelled copies of `F` in the edge-deleted subgraphs `G.deleteEdges {e}`
number `e(G) - e(F)` times the labelled copies of `F` in `G`. A copy of `F` in `G` uses exactly
`e(F)` of the edges of `G`. -/
theorem sum_labelledCopyCount_deleteEdges [Fintype G.edgeSet] [Fintype W] :
    ∑ e ∈ G.edgeFinset, (G.deleteEdges {e}).labelledCopyCount F =
      (G.edgeSet.ncard - F.edgeSet.ncard) * G.labelledCopyCount F := by
  classical
  have hsub (f : F.Copy G) : Sym2.map f '' F.edgeSet ⊆ G.edgeFinset := by
    rw [coe_edgeFinset]
    rintro _ ⟨e, he, rfl⟩
    exact f.toHom.map_mem_edgeSet he
  have hcard (f : F.Copy G) : (Sym2.map f '' F.edgeSet).ncard = F.edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)
  simp_rw [labelledCopyCount_deleteEdges, Set.disjoint_singleton_right]
  rw [sum_natCard_notMem_of_subset _ _ hsub hcard, ← Set.ncard_coe_finset, coe_edgeFinset,
    labelledCopyCount, Fintype.card_eq_nat_card]

/-- The counting identity behind Kelly's lemma for edges, for unlabelled copies: summed over the
edges `e` of `G`, the subgraphs of the edge-deleted subgraphs `G.deleteEdges {e}` isomorphic to `F`
number `e(G) - e(F)` times the subgraphs of `G` isomorphic to `F`. Such a subgraph of `G` has
exactly `e(F)` edges. -/
theorem sum_copyCount_deleteEdges [Fintype G.edgeSet] :
    ∑ e ∈ G.edgeFinset, (G.deleteEdges {e}).copyCount F =
      (G.edgeSet.ncard - F.edgeSet.ncard) * G.copyCount F := by
  have hsub (A : F.UnlabeledCopy G) : A.val.edgeSet ⊆ G.edgeFinset := by
    simpa using A.val.edgeSet_subset
  have hcard (A : F.UnlabeledCopy G) : A.val.edgeSet.ncard = F.edgeSet.ncard := by
    obtain ⟨i⟩ := A.property
    rw [← Subgraph.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective), Set.ncard_congr' i.mapEdgeSet.symm]
  simp_rw [copyCount_deleteEdges, Set.disjoint_singleton_right]
  rw [sum_natCard_notMem_of_subset _ _ hsub hcard, ← Set.ncard_coe_finset, coe_edgeFinset,
    copyCount, Fintype.card_eq_nat_card]

end Kelly

section KellyHypomorphic

variable {G H : SimpleGraph V}

/-- Edge-hypomorphic graphs have equal sums, over their edges, of any isomorphism-invariant quantity
of the edge-deleted subgraphs: the edge bijection matches the terms. -/
private theorem IsEdgeHypomorphic.sum_deleteEdges_eq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (h : G.IsEdgeHypomorphic H) (f : SimpleGraph V → ℕ)
    (hf : ∀ {A B : SimpleGraph V}, (A ≃g B) → f A = f B) :
    ∑ e ∈ G.edgeFinset, f (G.deleteEdges {e}) = ∑ e ∈ H.edgeFinset, f (H.deleteEdges {e}) := by
  obtain ⟨θ, hθ, hiso⟩ := h
  rw [← coe_edgeFinset, ← coe_edgeFinset] at hθ
  exact sum_nbij θ (fun _ he => hθ.mapsTo he) hθ.injOn hθ.surjOn fun e he =>
    hf (hiso e (mem_edgeFinset.1 he)).some

variable [Fintype V]

/-- **Kelly's lemma for edges**, labelled form: edge-hypomorphic graphs contain equally many
labelled copies of every graph with fewer edges. -/
theorem IsEdgeHypomorphic.labelledCopyCount_eq [Fintype W] (h : G.IsEdgeHypomorphic H)
    (F : SimpleGraph W) (hF : F.edgeSet.ncard < G.edgeSet.ncard) :
    G.labelledCopyCount F = H.labelledCopyCount F := by
  classical
  refine Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hF) ?_
  rw [← sum_labelledCopyCount_deleteEdges, h.ncard_edgeSet_eq, ← sum_labelledCopyCount_deleteEdges]
  exact h.sum_deleteEdges_eq _ fun i => i.labelledCopyCount_eq F

/-- **Kelly's lemma for edges**, unlabelled form: edge-hypomorphic graphs contain equally many
subgraphs isomorphic to any graph with fewer edges. -/
theorem IsEdgeHypomorphic.copyCount_eq (h : G.IsEdgeHypomorphic H) (F : SimpleGraph W)
    (hF : F.edgeSet.ncard < G.edgeSet.ncard) : G.copyCount F = H.copyCount F := by
  classical
  refine Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hF) ?_
  rw [← sum_copyCount_deleteEdges, h.ncard_edgeSet_eq, ← sum_copyCount_deleteEdges]
  exact h.sum_deleteEdges_eq _ fun i => i.copyCount_eq F

end KellyHypomorphic

end SimpleGraph
