/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Vertex reconstruction of simple graphs

`SimpleGraph.IsHypomorphic` compares the induced subgraphs obtained by deleting the same
vertex from two graphs. `SimpleGraph.IsReconstructible` asks whether these comparisons
determine a graph up to isomorphism. The definitions use Mathlib’s `SimpleGraph.induce`
and `SimpleGraph.Iso`. The degree sum formula gives
`SimpleGraph.sum_card_edgeFinset_induce_compl_singleton`. Together with
`SimpleGraph.card_edgeFinset_induce_compl_singleton_eq_of_isHypomorphic`, this yields
`SimpleGraph.card_edgeFinset_eq_of_isHypomorphic`.

See Bondy and Murty, *Graph Theory*, §2.7 for the finite graph reconstruction problem.
The predicates themselves do not require finiteness.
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

/-- If `G` is vertex-hypomorphic to `H`, then `H` is vertex-hypomorphic to `G`. -/
@[symm] theorem IsHypomorphic.symm {G H : SimpleGraph V} (h : G.IsHypomorphic H) :
    H.IsHypomorphic G :=
  isHypomorphic_iff.mpr fun v ↦ (isHypomorphic_iff.mp h v).map Iso.symm

/-- Vertex hypomorphism is transitive, by composing the isomorphisms after each deletion. -/
theorem IsHypomorphic.trans {G H K : SimpleGraph V}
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

-- Deleting either vertex leaves the same one-vertex graph, but only the complete graph has an edge.
example : ¬ (⊤ : SimpleGraph (Fin 2)).IsReconstructible := by
  intro h
  have hHyp : (⊤ : SimpleGraph (Fin 2)).IsHypomorphic ⊥ := by
    apply isHypomorphic_iff.mpr
    intro v
    have hEq : (⊤ : SimpleGraph (Fin 2)).induce ({v}ᶜ : Set (Fin 2)) =
        (⊥ : SimpleGraph (Fin 2)).induce ({v}ᶜ : Set (Fin 2)) := by
      ext a b
      have hSub : ∀ x y v : Fin 2, x ≠ v → y ≠ v → x = y := by decide
      have hab : a = b := Subtype.ext (hSub a b v a.property b.property)
      subst b
      simp
    rw [hEq]
    exact ⟨Iso.refl⟩
  obtain ⟨e⟩ := h.nonempty_iso hHyp
  have hAdj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  exact (bot_adj _ _).mp (e.map_adj_iff.mpr hAdj)

/-- Summing the edge counts of the vertex-deleted induced subgraphs counts each edge
once for every vertex other than its two endpoints. -/
theorem sum_card_edgeFinset_induce_compl_singleton [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, (G.induce ({v}ᶜ : Set V)).edgeFinset.card) =
      (Fintype.card V - 2) * G.edgeFinset.card := by
  have hadd (v : V) :
      (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
    rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
    exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)
  have hsum :
      (∑ v : V, (G.induce ({v}ᶜ : Set V)).edgeFinset.card) +
        2 * G.edgeFinset.card = Fintype.card V * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
    simp only [hadd, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [Nat.sub_mul]
  omega

/-- The induced subgraphs on the complement of `{v}` in vertex-hypomorphic graphs have
the same number of edges. -/
theorem card_edgeFinset_induce_compl_singleton_eq_of_isHypomorphic [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G.IsHypomorphic H) (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card = (H.induce ({v}ᶜ : Set V)).edgeFinset.card := by
  obtain ⟨e⟩ := h v
  exact e.card_edgeFinset_eq

/-- Vertex-hypomorphic graphs on a finite vertex type with at least three vertices have
the same number of edges (Bondy and Murty, *Graph Theory*, Corollary 2.22). -/
theorem card_edgeFinset_eq_of_isHypomorphic [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.IsHypomorphic H)
    (hV : 3 ≤ Fintype.card V) : G.edgeFinset.card = H.edgeFinset.card := by
  classical
  have hsum :
      (∑ v : V, (G.induce ({v}ᶜ : Set V)).edgeFinset.card) =
        ∑ v : V, (H.induce ({v}ᶜ : Set V)).edgeFinset.card := by
    apply Finset.sum_congr rfl
    intro v _
    exact card_edgeFinset_induce_compl_singleton_eq_of_isHypomorphic h v
  rw [G.sum_card_edgeFinset_induce_compl_singleton,
    H.sum_card_edgeFinset_induce_compl_singleton] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

end SimpleGraph
