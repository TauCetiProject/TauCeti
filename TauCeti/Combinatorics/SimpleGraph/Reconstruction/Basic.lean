/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card

/-!
# Hypomorphic and reconstructible graphs

Deleting a vertex `v` from a simple graph `G` on `V` leaves the induced graph `G.induce {v}ᶜ` on
the other vertices, the *vertex-deleted subgraph* `G − v`. The reconstruction problem asks whether
a graph is determined, up to isomorphism, by its vertex-deleted subgraphs.

Two graphs `G` and `H` on the same vertex type are *hypomorphic* when `G − v` and `H − v` are
isomorphic for every vertex `v`: their decks are matched by the identity of `V`. A graph is
*reconstructible* when it is isomorphic to every graph hypomorphic to it. Since the condition ranges
over all graphs on `V`, this is the same as asking it of every graph whose deck agrees with that of
`G` up to a relabelling of the vertices, as in Bondy and Murty.

The two-vertex graphs show that the reconstruction conjecture needs at least three vertices: the
complete graph `K₂` and the edgeless graph on two vertices are hypomorphic, both decks consisting
of two one-vertex graphs, and they are not isomorphic. On at least three vertices the complete
graph is reconstructible.

## Main definitions

* `SimpleGraph.IsHypomorphic G H`: `G.induce {v}ᶜ` and `H.induce {v}ᶜ` are isomorphic for every
  vertex `v`.
* `SimpleGraph.IsReconstructible G`: every graph hypomorphic to `G` is isomorphic to `G`.

## Main results

* `SimpleGraph.IsHypomorphic.refl`, `SimpleGraph.IsHypomorphic.symm`,
  `SimpleGraph.IsHypomorphic.trans`: hypomorphism is an equivalence relation.
* `SimpleGraph.isHypomorphic_top_bot_fin_two` and
  `SimpleGraph.not_isReconstructible_top_fin_two`: `K₂` is hypomorphic to the edgeless graph on
  two vertices, so it is not reconstructible.
* `SimpleGraph.isReconstructible_top`: on at least three vertices the complete graph is
  reconstructible.

## References

* J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer, 2008,
  §2.7.
* P. J. Kelly, *A congruence theorem for trees*, Pacific J. Math. 7 (1957) 961–968.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G H K : SimpleGraph V}

/-- Two graphs on the same vertex type are *hypomorphic* when, for every vertex `v`, the graphs
`G.induce {v}ᶜ` and `H.induce {v}ᶜ` obtained by deleting `v` are isomorphic. -/
def IsHypomorphic (G H : SimpleGraph V) : Prop :=
  ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {v}ᶜ)

theorem isHypomorphic_iff : G.IsHypomorphic H ↔ ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {v}ᶜ) :=
  Iff.rfl

@[refl]
theorem IsHypomorphic.refl (G : SimpleGraph V) : G.IsHypomorphic G := fun _ => ⟨Iso.refl⟩

theorem IsHypomorphic.rfl : G.IsHypomorphic G := IsHypomorphic.refl G

@[symm]
theorem IsHypomorphic.symm (h : G.IsHypomorphic H) : H.IsHypomorphic G :=
  fun v => (h v).map Iso.symm

theorem isHypomorphic_comm : G.IsHypomorphic H ↔ H.IsHypomorphic G :=
  ⟨IsHypomorphic.symm, IsHypomorphic.symm⟩

@[trans]
theorem IsHypomorphic.trans (hGH : G.IsHypomorphic H) (hHK : H.IsHypomorphic K) :
    G.IsHypomorphic K :=
  fun v => (hGH v).map fun e => e.trans (hHK v).some

/-- A graph is *reconstructible* when every graph on the same vertex type that is hypomorphic to it
is isomorphic to it. -/
def IsReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, G.IsHypomorphic H → Nonempty (G ≃g H)

theorem isReconstructible_iff :
    G.IsReconstructible ↔ ∀ H : SimpleGraph V, G.IsHypomorphic H → Nonempty (G ≃g H) :=
  Iff.rfl

theorem IsReconstructible.nonempty_iso (hG : G.IsReconstructible) (h : G.IsHypomorphic H) :
    Nonempty (G ≃g H) :=
  hG H h

/-- Deleting either vertex of `K₂`, or of the edgeless graph on two vertices, leaves a single
vertex, so the two graphs are hypomorphic. -/
theorem isHypomorphic_top_bot_fin_two : (⊤ : SimpleGraph (Fin 2)).IsHypomorphic ⊥ := fun v =>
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
    e.map_adj_iff.2 ((top_adj _ _).2 (by decide : (0 : Fin 2) ≠ 1))

/-- On at least three vertices the complete graph is reconstructible: a graph hypomorphic to it is
complete, since any two vertices survive the deletion of some third vertex. -/
theorem isReconstructible_top [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsReconstructible := by
  intro H h
  suffices H = ⊤ by subst this; exact ⟨Iso.refl⟩
  ext u w
  refine ⟨Adj.ne, fun huw => ?_⟩
  classical
  -- A vertex `v` other than `u` and `w` exists, and `u ∼ w` survives in `H.induce {v}ᶜ`.
  obtain ⟨v, hv, hvw⟩ := (Finset.univ.erase u).exists_mem_ne
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; lia) w
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv
  obtain ⟨e⟩ := h v
  have hne : e.symm ⟨u, hvu.symm⟩ ≠ e.symm ⟨w, hvw.symm⟩ :=
    e.symm.injective.ne (Subtype.coe_ne_coe.1 huw)
  simpa using e.map_adj_iff.2 ((top_adj _ _).2 (Subtype.coe_ne_coe.2 hne))

end SimpleGraph
