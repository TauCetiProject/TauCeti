/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Vertex reconstruction of simple graphs

`SimpleGraph.IsHypomorphic` compares the induced subgraphs obtained by deleting the same
vertex from two graphs. `SimpleGraph.IsReconstructible` asks whether these comparisons
determine a graph up to isomorphism. The definitions use Mathlib’s `SimpleGraph.induce`
and `SimpleGraph.Iso`.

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

-- Deleting either vertex leaves the same one-vertex graph, but only the complete graph has an edge.
example : ¬ (⊤ : SimpleGraph (Fin 2)).IsReconstructible := by
  rw [isReconstructible_iff]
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
  obtain ⟨e⟩ := h ⊥ hHyp
  have hAdj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  exact (bot_adj _ _).mp (e.map_adj_iff.mpr hAdj)

end SimpleGraph
