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

The two-vertex graphs show that the reconstruction conjecture needs at least three vertices: the
complete graph `K₂` and the edgeless graph on two vertices are hypomorphic, both decks consisting
of two one-vertex graphs, and they are not isomorphic.

## Main results

* `SimpleGraph.IsHypomorphic.refl`, `SimpleGraph.IsHypomorphic.symm`,
  `SimpleGraph.IsHypomorphic.trans`: hypomorphism is an equivalence relation.
* `SimpleGraph.nonempty_iso_of_iso_induce_compl_singleton`: an isomorphism between the graphs
  obtained by deleting a vertex `v` extends to the whole graphs, fixing `v`, when it matches the
  neighbours of `v`.
* `SimpleGraph.isHypomorphic_top_bot_fin_two` and
  `SimpleGraph.not_isReconstructible_top_fin_two`: `K₂` is hypomorphic to the edgeless graph on
  two vertices, so it is not reconstructible.
* `SimpleGraph.IsHypomorphic.ncard_edgeSet_eq`: on at least three vertices, hypomorphic graphs
  have the same number of edges.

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

/-- An isomorphism `ψ` between the vertex-deleted subgraphs of `G` and `H` at the same vertex `v`
extends to an isomorphism `G ≃g H` fixing `v` when it matches the neighbours of `v`: each vertex
`x ≠ v` is adjacent to `v` in `G` exactly when `ψ x` is adjacent to `v` in `H`. -/
theorem nonempty_iso_of_iso_induce_compl_singleton {G H : SimpleGraph V} {v : V}
    (ψ : G.induce ({v}ᶜ : Set V) ≃g H.induce ({v}ᶜ : Set V))
    (h : ∀ x : ({v}ᶜ : Set V), G.Adj v x ↔ H.Adj v (ψ x)) : Nonempty (G ≃g H) := by
  classical
  -- Extend `ψ` by the identity on `{v}`, the complement of the vertex set it permutes.
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype ψ.toEquiv
  have hσv : σ v = v := Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)
  have hσ (x : ({v}ᶜ : Set V)) : σ x = ψ x := Equiv.Perm.ofSubtype_apply_coe _ x
  refine ⟨⟨σ, fun {a b} => ?_⟩⟩
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha hb
    simp
  · subst ha
    rw [hσv, hσ ⟨b, hb⟩]
    exact (h ⟨b, hb⟩).symm
  · subst hb
    rw [hσv, hσ ⟨a, ha⟩, G.adj_comm, H.adj_comm]
    exact (h ⟨a, ha⟩).symm
  · rw [hσ ⟨a, ha⟩, hσ ⟨b, hb⟩]
    simpa only [comap_adj, Function.Embedding.subtype_apply] using
      ψ.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)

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
