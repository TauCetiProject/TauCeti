/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Vertex reconstruction of simple graphs

`SimpleGraph.IsHypomorphic` compares the induced subgraphs obtained by deleting the same
vertex from two graphs. `SimpleGraph.IsReconstructible` asks whether these comparisons
determine a graph up to isomorphism. The definitions use Mathlib’s `SimpleGraph.induce`
and `SimpleGraph.Iso`.

For a finite vertex type of size `n`, `SimpleGraph.sum_ncard_edgeSet_induce_compl_singleton`
counts each edge `n - 2` times in the sum of the vertex-deleted edge counts.
Corresponding deletions of vertex-hypomorphic graphs have equal edge-set `Set.ncard` values
(`SimpleGraph.IsHypomorphic.ncard_edgeSet_induce_compl_singleton_eq`), so the graphs themselves
have the same number of edges on a finite vertex type with at least three vertices
(`SimpleGraph.IsHypomorphic.ncard_edgeSet_eq`). Subtracting the edge count after deleting a
vertex from the total recovers its degree, so corresponding vertices have equal degrees
(`SimpleGraph.IsHypomorphic.degree_eq`).

See Bondy and Murty, *Graph Theory*, §2.7 for the finite graph reconstruction problem.
The predicates themselves do not require finiteness.

`SimpleGraph.IsHypomorphic` matches the two decks by the identity of the vertex type, while the
reconstruction problem only asks that the multisets of isomorphism classes of the cards agree. For
reconstructibility the two readings coincide: if `G − v` is isomorphic to `H − τ v` for a bijection
`τ`, then the pullback `H.comap τ` is isomorphic to `H` and hypomorphic to `G`
(`SimpleGraph.isHypomorphic_comap_iff`). So a reconstructible graph is isomorphic to every graph
whose deck matches its own along some bijection, and reconstructibility is a property of the
isomorphism class of a graph (`SimpleGraph.Iso.isReconstructible_iff`).

The two-vertex graphs show that the reconstruction conjecture needs at least three vertices: the
complete graph `K₂` and the edgeless graph on two vertices are hypomorphic, both decks consisting
of two one-vertex graphs, and they are not isomorphic.

## Main results

* `SimpleGraph.IsHypomorphic.refl`, `SimpleGraph.IsHypomorphic.symm`,
  `SimpleGraph.IsHypomorphic.trans`: hypomorphism is an equivalence relation.
* `SimpleGraph.isHypomorphic_top_bot_fin_two` and
  `SimpleGraph.not_isReconstructible_top_fin_two`: `K₂` is hypomorphic to the edgeless graph on
  two vertices, so it is not reconstructible.
* `SimpleGraph.IsHypomorphic.ncard_edgeSet_eq`: on at least three vertices, hypomorphic graphs
  have the same number of edges.
* `SimpleGraph.isHypomorphic_comap_iff`: `G` is hypomorphic to the pullback of `H` along `τ`
  exactly when `G − v` is isomorphic to `H − τ v` for every vertex `v`.
* `SimpleGraph.IsReconstructible.nonempty_iso_of_forall_nonempty_iso_induce` and
  `SimpleGraph.isReconstructible_iff_forall_perm`: a reconstructible graph is isomorphic to every
  graph whose deck matches its own after relabelling the deleted vertices, and this characterises
  reconstructibility.
* `SimpleGraph.Iso.isReconstructible_iff`: reconstructibility is invariant under isomorphism.

## References

* J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer, 2008,
  §2.7.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- Graphs `G` and `H` on the same vertex type are vertex-hypomorphic if, for every
vertex `v`, their induced subgraphs on the complement of `{v}` are isomorphic. -/
def IsHypomorphic (G H : SimpleGraph V) : Prop :=
  ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({v}ᶜ : Set V))

/-- `G.IsHypomorphic H` holds exactly when each pair of vertex-deleted subgraphs is isomorphic.
This equivalence is not a simp rule, so simplification preserves the predicate rather than
expanding it into a universal quantifier. -/
theorem isHypomorphic_iff {G H : SimpleGraph V} :
    G.IsHypomorphic H ↔
      ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({v}ᶜ : Set V)) :=
  Iff.rfl

/-- Every graph is vertex-hypomorphic to itself. -/
@[refl] theorem IsHypomorphic.refl (G : SimpleGraph V) : G.IsHypomorphic G :=
  isHypomorphic_iff.mpr fun _ ↦ ⟨Iso.refl⟩

/-- Every graph is vertex-hypomorphic to itself, with the graph implicit. -/
theorem IsHypomorphic.rfl {G : SimpleGraph V} : G.IsHypomorphic G := IsHypomorphic.refl G

/-- If `G` is vertex-hypomorphic to `H`, then `H` is vertex-hypomorphic to `G`. -/
@[symm] theorem IsHypomorphic.symm {G H : SimpleGraph V} (h : G.IsHypomorphic H) :
    H.IsHypomorphic G :=
  isHypomorphic_iff.mpr fun v ↦ (isHypomorphic_iff.mp h v).map Iso.symm

/-- Vertex hypomorphism is transitive, by composing the isomorphisms after each deletion. -/
@[trans] theorem IsHypomorphic.trans {G H K : SimpleGraph V}
    (hGH : G.IsHypomorphic H) (hHK : H.IsHypomorphic K) : G.IsHypomorphic K := by
  apply isHypomorphic_iff.mpr
  intro v
  obtain ⟨eGH⟩ := isHypomorphic_iff.mp hGH v
  obtain ⟨eHK⟩ := isHypomorphic_iff.mp hHK v
  exact ⟨eGH.trans eHK⟩

/-- Vertex hypomorphism is unchanged by swapping the two graphs. -/
theorem isHypomorphic_comm {G H : SimpleGraph V} : G.IsHypomorphic H ↔ H.IsHypomorphic G :=
  ⟨IsHypomorphic.symm, IsHypomorphic.symm⟩

/-- A graph `G` is vertex-reconstructible if every graph `H` on the same vertex type
with `G.IsHypomorphic H` is isomorphic to `G`. -/
def IsReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, G.IsHypomorphic H → Nonempty (G ≃g H)

/-- `G.IsReconstructible` is equivalent to having an isomorphism to every hypomorphic graph.
This equivalence is not a simp rule, so simplification does not introduce a quantifier over
all graphs on the vertex type. -/
theorem isReconstructible_iff {G : SimpleGraph V} :
    G.IsReconstructible ↔ ∀ H : SimpleGraph V, G.IsHypomorphic H → Nonempty (G ≃g H) :=
  Iff.rfl

/-- A vertex-reconstructible graph is isomorphic to any graph vertex-hypomorphic to it. -/
theorem IsReconstructible.nonempty_iso {G H : SimpleGraph V}
    (hG : G.IsReconstructible) (hH : G.IsHypomorphic H) : Nonempty (G ≃g H) :=
  isReconstructible_iff.mp hG H hH

/-- A graph is vertex-reconstructible if it is isomorphic to every vertex-hypomorphic graph. -/
theorem IsReconstructible.of_forall {G : SimpleGraph V}
    (h : ∀ H : SimpleGraph V, G.IsHypomorphic H → Nonempty (G ≃g H)) : G.IsReconstructible :=
  isReconstructible_iff.mpr h

/-! ### Decks matched up to relabelling -/

section Relabel

variable {W : Type*}

/-- A graph `G` is vertex-hypomorphic to the pullback of `H` along a bijection `τ` exactly when
`G − v` is isomorphic to `H − τ v` for every vertex `v`, that is, when the decks of `G` and `H`
agree once the deleted vertices are matched by `τ`. -/
theorem isHypomorphic_comap_iff {G : SimpleGraph V} {H : SimpleGraph W} (τ : V ≃ W) :
    G.IsHypomorphic (H.comap τ) ↔
      ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({τ v}ᶜ : Set W)) := by
  refine isHypomorphic_iff.trans <| forall_congr' fun v => ?_
  -- Pulling back along `τ` and deleting `v` is isomorphic to deleting `τ v`.
  let e : (H.comap τ).induce ({v}ᶜ : Set V) ≃g H.induce ({τ v}ᶜ : Set W) :=
    (Iso.comap τ H).induce (τ.bijOn fun _ => by simp)
  exact ⟨fun ⟨i⟩ => ⟨i.trans e⟩, fun ⟨i⟩ => ⟨i.trans e.symm⟩⟩

/-- A reconstructible graph `G` is determined up to isomorphism by its deck, with the cards
matched along any bijection of vertex types: if `G − v` is isomorphic to `H − τ v` for every vertex
`v`, then `G` is isomorphic to `H`. -/
theorem IsReconstructible.nonempty_iso_of_forall_nonempty_iso_induce {G : SimpleGraph V}
    (hG : G.IsReconstructible) {H : SimpleGraph W} (τ : V ≃ W)
    (h : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({τ v}ᶜ : Set W))) :
    Nonempty (G ≃g H) :=
  (hG.nonempty_iso ((isHypomorphic_comap_iff τ).2 h)).map fun i => i.trans (Iso.comap τ H)

/-- A graph is vertex-reconstructible exactly when it is isomorphic to every graph `H` on the same
vertex type whose deck agrees with its own after relabelling the deleted vertices by some
permutation `τ`: matching the cards by the identity, as `SimpleGraph.IsHypomorphic` does, loses
nothing. -/
theorem isReconstructible_iff_forall_perm {G : SimpleGraph V} :
    G.IsReconstructible ↔ ∀ (H : SimpleGraph V) (τ : Equiv.Perm V),
      (∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({τ v}ᶜ : Set V))) →
        Nonempty (G ≃g H) :=
  ⟨fun hG _ τ h => hG.nonempty_iso_of_forall_nonempty_iso_induce τ h,
    fun h => .of_forall fun H hH => h H (Equiv.refl V) (isHypomorphic_iff.mp hH)⟩

/-- Reconstructibility transfers along an isomorphism: the deck of `G'` is the deck of `G`
relabelled by `φ`. -/
private theorem IsReconstructible.of_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : G.IsReconstructible) (φ : G ≃g G') : G'.IsReconstructible :=
  .of_forall fun H h =>
    (hG.nonempty_iso_of_forall_nonempty_iso_induce φ.toEquiv fun v =>
      (isHypomorphic_iff.mp h (φ v)).map
        ((φ.induce (φ.toEquiv.bijOn fun _ => by simp [φ.injective.eq_iff])).trans)).map
      φ.symm.trans

/-- Vertex-reconstructibility is invariant under isomorphism, also between graphs on different
vertex types: it is a property of the isomorphism class of a graph. -/
theorem Iso.isReconstructible_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    G.IsReconstructible ↔ G'.IsReconstructible :=
  ⟨fun hG => hG.of_iso φ, fun hG' => hG'.of_iso φ.symm⟩

end Relabel

/-- Deleting either vertex of `K₂`, or of the edgeless graph on two vertices, leaves a single
vertex, so the two graphs are hypomorphic. -/
theorem isHypomorphic_top_bot_fin_two : (⊤ : SimpleGraph (Fin 2)).IsHypomorphic ⊥ :=
  isHypomorphic_iff.mpr fun _ =>
    ⟨{ toEquiv := Equiv.refl _
       map_rel_iff' := fun {a b} => by
         have ha := a.property
         have hb := b.property
         simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha hb
         simp only [comap_adj, Function.Embedding.subtype_apply, bot_adj, top_adj, false_iff,
           not_not]
         lia }⟩

/-- `K₂` is not reconstructible: it is hypomorphic to the edgeless graph on two vertices, which has
no edge. -/
theorem not_isReconstructible_top_fin_two : ¬(⊤ : SimpleGraph (Fin 2)).IsReconstructible :=
  fun h =>
    let ⟨e⟩ := h.nonempty_iso isHypomorphic_top_bot_fin_two
    (bot_adj _ _).mp (e.map_adj_iff.2 ((top_adj _ _).2 (by decide : (0 : Fin 2) ≠ 1)))

/-- The induced subgraphs on the complement of `{v}` in vertex-hypomorphic graphs have
equal edge-set `Set.ncard` values, without a finiteness assumption. -/
theorem IsHypomorphic.ncard_edgeSet_induce_compl_singleton_eq {G H : SimpleGraph V}
    (h : G.IsHypomorphic H) (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeSet.ncard = (H.induce ({v}ᶜ : Set V)).edgeSet.ncard := by
  obtain ⟨e⟩ := isHypomorphic_iff.mp h v
  exact Set.ncard_congr' e.mapEdgeSet

/-- Vertex-hypomorphic graphs on a finite vertex type with at least three vertices have
the same number of edges (Bondy and Murty, *Graph Theory*, Corollary 2.22). -/
theorem IsHypomorphic.ncard_edgeSet_eq {G H : SimpleGraph V} (h : G.IsHypomorphic H)
    (hV : 3 ≤ Nat.card V) : G.edgeSet.ncard = H.edgeSet.ncard := by
  let : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite V
  have hcard : 3 ≤ Fintype.card V := Nat.card_eq_fintype_card (α := V) ▸ hV
  have hsum :
      (∑ v : V, (G.induce ({v}ᶜ : Set V)).edgeSet.ncard) =
        ∑ v : V, (H.induce ({v}ᶜ : Set V)).edgeSet.ncard :=
    Fintype.sum_congr _ _ h.ncard_edgeSet_induce_compl_singleton_eq
  rw [G.sum_ncard_edgeSet_induce_compl_singleton,
    H.sum_ncard_edgeSet_induce_compl_singleton] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

/-- Corresponding vertices of vertex-hypomorphic graphs have equal degree when the common vertex
type is finite and has at least three vertices (Bondy and Murty, *Graph Theory*,
Corollary 2.22). -/
theorem IsHypomorphic.degree_eq {G H : SimpleGraph V} (h : G.IsHypomorphic H)
    (hV : 3 ≤ Nat.card V) (v : V) [Fintype (G.neighborSet v)] [Fintype (H.neighborSet v)] :
    G.degree v = H.degree v := by
  rw [← G.ncard_neighborSet, ← H.ncard_neighborSet]
  classical
  let : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite V
  have degree_from_deletion (K : SimpleGraph V) :
      (K.neighborSet v).ncard = K.edgeSet.ncard - (K.induce ({v}ᶜ : Set V)).edgeSet.ncard := by
    simp only [← coe_edgeFinset, Set.ncard_coe_finset, K.ncard_neighborSet,
      K.card_edgeFinset_induce_compl_singleton, K.card_edgeFinset_deleteIncidenceSet]
    have hle : K.degree v ≤ K.edgeFinset.card := K.degree_le_card_edgeFinset v
    omega
  rw [degree_from_deletion G, degree_from_deletion H, h.ncard_edgeSet_eq hV,
    h.ncard_edgeSet_induce_compl_singleton_eq v]

end SimpleGraph
