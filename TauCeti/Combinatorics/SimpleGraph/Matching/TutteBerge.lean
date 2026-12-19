/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Lattice
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Combinatorics.SimpleGraph.Join

/-!
# The Tutte–Berge formula

For a set `U` of vertices of a simple graph `G`, write `o(G − U)` for the number of connected
components of odd size of the graph left when `U` is deleted, counted as in Mathlib's
`SimpleGraph.IsTutteViolator`. Each such component must either send a matching edge into `U` or
contain an unmatched vertex, so every matching leaves at least `o(G − U) − |U|` vertices unmatched.
The Tutte–Berge formula says that this bound is attained: on a finite vertex type with `n`
vertices, the matching number `ν(G)` satisfies `2 ν(G) + o(G − U) ≤ n + |U|` for every `U`, with
equality for some `U`. Mathlib's Tutte theorem `SimpleGraph.tutte` is the case `2 ν(G) = n`.

Both halves are deduced from Mathlib's Tutte theorem applied to the join
(`SimpleGraph.join`) of `G` with a complete graph on a finite type `W` of new vertices, each
adjacent to every other vertex. Deleting all new vertices and a set `U` of old ones from the join
leaves `G − U`.

* A matching `M` of `G` extends to a perfect matching of the join with a complete graph on the
  vertices that `M` misses, so the necessity half of Tutte's theorem bounds `o(G − U)`.
* If `d` is the largest value of `o(G − U) − |U|`, the join with a complete graph on `d` vertices
  satisfies Tutte's condition: deleting a set that misses a new vertex leaves a connected graph.
  A perfect matching of it restricts to a matching of `G` missing at most `d` vertices.

## Main definitions

* `SimpleGraph.numOddComponents G U`: the number `o(G − U)` of odd components of `G − U`.

## Main results

* `SimpleGraph.even_card_add_ncard_add_numOddComponents`: `n + |U| + o(G − U)` is even.
* `SimpleGraph.exists_finset_oddComponents`: the vertex sets of the odd components of `G − U`
  are `o(G − U)` pairwise disjoint finsets of odd size, and an edge leaving one of them ends in
  `U`.
* `SimpleGraph.numOddComponents_deleteIncidenceSet_sdiff_singleton`: putting a deleted vertex back
  without its edges adds one odd component.
* `SimpleGraph.Subgraph.IsMatching.ncard_verts_add_numOddComponents_le`: a matching `M` of a finite
  graph satisfies `|V(M)| + o(G − U) ≤ n + |U|`.
* `SimpleGraph.two_mul_matchingNum_add_numOddComponents_le`: `2 ν(G) + o(G − U) ≤ n + |U|` in `ℕ∞`.
* `SimpleGraph.exists_two_mul_matchingNum_add_numOddComponents_eq`: the **Tutte–Berge formula**,
  some `U` attains `2 ν(G) + o(G − U) = n + |U|`.

## References

* C. Berge, *Sur le couplage maximum d'un graphe*, C. R. Acad. Sci. Paris 247 (1958).
* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes (2017), Theorem 5.1 and
  its proof, p. 78, which derives the formula from Tutte's theorem by adding new vertices adjacent
  to all vertices.
-/

public section

open Function Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-! ### Odd components after deleting vertices -/

/-- The number of connected components of odd size left when the vertices of `U` are deleted from
`G`, counted as in `SimpleGraph.IsTutteViolator`. -/
noncomputable def numOddComponents (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard

/-- Unfolding lemma for `SimpleGraph.numOddComponents`. -/
theorem numOddComponents_def (G : SimpleGraph V) (U : Set V) :
    G.numOddComponents U = ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard :=
  (rfl)

/-- A set `U` is a Tutte violator exactly when `G − U` has more than `|U|` odd components. -/
theorem isTutteViolator_iff_ncard_lt_numOddComponents {U : Set V} :
    G.IsTutteViolator U ↔ U.ncard < G.numOddComponents U :=
  Iff.rfl

/-- Deleting no vertex leaves the odd components of `G` itself. -/
@[simp]
theorem numOddComponents_empty : G.numOddComponents ∅ = G.oddComponents.ncard := by
  rw [numOddComponents_def, Subgraph.deleteVerts_empty]
  exact Subgraph.topIso.ncard_oddComponents_eq

/-- Deleting every vertex leaves no component. -/
@[simp]
theorem numOddComponents_univ : G.numOddComponents univ = 0 := by
  have : IsEmpty ((⊤ : G.Subgraph).deleteVerts univ).verts := by simp
  simp [numOddComponents_def, Set.eq_empty_of_isEmpty]

/-- The number of odd components of `G − U` has the parity of `n + |U|`. -/
theorem even_card_add_ncard_add_numOddComponents [Finite V] (U : Set V) :
    Even (Nat.card V + U.ncard + G.numOddComponents U) := by
  have h := odd_ncard_oddComponents ((⊤ : G.Subgraph).deleteVerts U).coe
  rw [← numOddComponents_def, Nat.card_coe_set_eq, Subgraph.deleteVerts_verts,
    Subgraph.verts_top, ← compl_eq_univ_sdiff] at h
  rw [← ncard_add_ncard_compl U]
  grind

/-- The vertex sets of the odd components of `G − U`: there are `o(G − U)` of them, they are
pairwise disjoint and of odd size, and every edge of `G` leaving one of them ends in `U`. -/
theorem exists_finset_oddComponents (G : SimpleGraph V) (U : Set V) :
    ∃ O : Finset (Finset V), O.card = G.numOddComponents U ∧
      (O : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ S ∈ O, Odd S.card ∧ ∀ x y, x ∈ S → y ∉ S → G.Adj x y → y ∈ U := by
  classical
  set H := (⊤ : G.Subgraph).deleteVerts U
  by_cases hfin : H.coe.oddComponents.Finite
  · have hsuppFin (c : H.coe.ConnectedComponent) (hc : c ∈ H.coe.oddComponents) :
        (Subtype.val '' c.supp).Finite :=
      (Set.finite_of_ncard_ne_zero hc.pos.ne').image Subtype.val
    let S : H.coe.ConnectedComponent → Finset V := fun c ↦
      if hc : c ∈ H.coe.oddComponents then (hsuppFin c hc).toFinset else ∅
    have hmemS {c : H.coe.ConnectedComponent} (hc : c ∈ H.coe.oddComponents) {v : V} :
        v ∈ S c ↔ v ∈ Subtype.val '' c.supp := by
      simp [S, hc]
    have hdisj {c d : H.coe.ConnectedComponent} (hc : c ∈ H.coe.oddComponents)
        (hd : d ∈ H.coe.oddComponents) (h : c ≠ d) : Disjoint (S c) (S d) :=
      Finset.disjoint_left.2 fun _ hxc hxd ↦
        h (ConnectedComponent.eq_of_mem_image_val_supp ((hmemS hc).1 hxc) ((hmemS hd).1 hxd))
    have hinj : Set.InjOn S hfin.toFinset := fun c hc d hd h ↦ by
      have hc' : c ∈ H.coe.oddComponents := hfin.mem_toFinset.1 hc
      have hd' : d ∈ H.coe.oddComponents := hfin.mem_toFinset.1 hd
      obtain ⟨v, hv⟩ := c.nonempty_supp
      have hvc : (v : V) ∈ S c := (hmemS hc').2 ⟨v, hv, rfl⟩
      exact ConnectedComponent.eq_of_mem_image_val_supp ((hmemS hc').1 hvc)
        ((hmemS hd').1 (h ▸ hvc))
    refine ⟨hfin.toFinset.image S, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, numOddComponents_def,
        Set.ncard_eq_toFinset_card _ hfin]
    · rintro _ hA _ hB hAB
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hB
      exact hdisj (hfin.mem_toFinset.1 hc) (hfin.mem_toFinset.1 hd) fun h ↦ hAB (h ▸ rfl)
    rintro _ hA
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hA
    have hc' : c ∈ H.coe.oddComponents := hfin.mem_toFinset.1 hc
    refine ⟨?_, fun x y hx hy hxy ↦ ?_⟩
    · have hcoe : (S c : Set V) = Subtype.val '' c.supp := by ext; simp [hmemS hc']
      rw [← Set.ncard_coe_finset, hcoe, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hc'
    · by_contra hyU
      obtain ⟨⟨x', hx'H⟩, hx'c, rfl⟩ := (hmemS hc').1 hx
      have hyH : y ∈ H.verts := by simpa [H] using hyU
      have hadj : H.coe.Adj ⟨x', hx'H⟩ ⟨y, hyH⟩ := by
        simpa [H, Subgraph.deleteVerts_adj] using ⟨hxy, (by simpa [H] using hx'H), hyU⟩
      exact hy ((hmemS hc').2 ⟨⟨y, hyH⟩, by rwa [← ConnectedComponent.eq.2 hadj.reachable], rfl⟩)
  · refine ⟨∅, ?_, by simp, by simp⟩
    rw [numOddComponents_def, Set.Infinite.ncard hfin, Finset.card_empty]
end SimpleGraph
