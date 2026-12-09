/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Flow.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Menger.Edge
public import TauCeti.Combinatorics.Network.Menger.Reduction.Edge

/-!
# The auxiliary-network reduction for edge Menger in multigraphs

Let `G : Graph α β` be a multigraph with finitely many actual vertices and let `A` and `B` be
disjoint sets of actual vertices. Edge-disjoint paths of `G` from `A` to `B` are counted by a
maximum flow of the auxiliary network `TauCeti.edgeMengerCapacity` built on the bidirected arrow
family `Graph.BidirectedHom G`: every nonloop edge gives one arrow in each direction and a loop a
single loop arrow, all of capacity one; a fresh source is joined to every vertex of `A`, every
vertex of `B` is joined to a fresh sink, and these new arrows have capacity one more than the
number of original arrows.

This file supplies the four certificates of that reduction for multigraphs.

* A finite family of pairwise edge-disjoint trails from `A` to `B` gives an auxiliary flow whose
  value is the number of trails.
* Every integral auxiliary flow gives as many pairwise edge-disjoint paths of `G` from `A` to `B`,
  with no internal vertex in either set. A flow may send units along both arrows of one edge;
  its acyclic normalization does not, so no edge is shared even in opposite directions, while
  distinct parallel edges stay distinct.
* For an auxiliary cut smaller than the large terminal capacity, the edges of `G` crossing its
  original vertices separate `B` from `A`, and there are exactly as many of them as the capacity
  of the cut.
* Every finite set of edges whose deletion separates `B` from `A` gives an auxiliary cut whose
  capacity is at most its size.

The last bound is not the directed one applied to the arrows of the deleted edges, which can be
twice as many as the edges. It uses the set of vertices reachable from `A` after the deletion
instead: each edge crossing that set gives exactly one arrow leaving it
(`Graph.arrowSum_one_bidirectedHom`).

## Main results

* `Graph.edgeMengerFlowOfTrails` and `Graph.val_edgeMengerFlowOfTrails`: edge-disjoint trails give
  an auxiliary flow of their number.
* `TauCeti.Flow.exists_edgeDisjoint_paths_card_eq_val_edgeMenger`: integral auxiliary flows give
  equally many edge-disjoint paths.
* `Graph.arrowSum_edgeMengerCapacity_eq_ncard_edgeCut` and
  `Graph.isEdgeSetSeparator_edgeCut_of_arrowSum_edgeMengerCapacity_lt`: a small auxiliary cut gives
  an edge separator of exactly its capacity.
* `Graph.exists_arrowSum_edgeMengerCapacity_le_card_of_isEdgeSetSeparator`: an edge separator gives
  an auxiliary cut of no greater capacity.

## References

* L. R. Ford, D. R. Fulkerson, *Maximal flow through a network*, Canad. J. Math. 8 (1956).
* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Springer, 2009,
  Section 3.2.4.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Sections 9.1 and 9.2.
-/

public section

open Finset Sum TauCeti
open scoped Graph

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}
  [Fintype V(G)] [DecidableEq V(G)] [∀ x y, Fintype (G.BidirectedHom x y)] {A B : Finset V(G)}

/-! ### From edge-disjoint trails to auxiliary flows -/

/-- The flow of the edge-Menger auxiliary network of the bidirected arrow family carried by a
finite family of pairwise edge-disjoint trails of `G`, each from a vertex of `A` to a vertex of
`B`: one unit along each trail. -/
noncomputable def edgeMengerFlowOfTrails {k : ℕ} {a b : Fin k → V(G)}
    (P : ∀ i, G.Walk (a i) (b i)) (hAB : Disjoint A B) (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hP : ∀ i, (P i).IsTrail) (hdisj : Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) :
    Flow (edgeMengerCapacity (Q := G.BidirectedHom) A B) (inr false) (inr true) :=
  TauCeti.edgeMengerFlowOfPaths (fun i ↦ Walk.bidirectedEquiv G (a i) (b i) (P i)) hAB ha hb
    (fun i ↦ by
      rw [Walk.bidirectedEquiv_apply]
      exact (hP i).nodup_arrows_toBidirected _)
    fun _ _ hij ↦ by
      simp only [Walk.bidirectedEquiv_apply]
      exact Walk.disjoint_arrows_toBidirected (hdisj hij) _ _

/-- The flow carried by a family of pairwise edge-disjoint trails has value equal to the number of
trails. -/
@[simp]
theorem val_edgeMengerFlowOfTrails {k : ℕ} {a b : Fin k → V(G)}
    (P : ∀ i, G.Walk (a i) (b i)) (hAB : Disjoint A B) (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hP : ∀ i, (P i).IsTrail) (hdisj : Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) :
    (edgeMengerFlowOfTrails P hAB ha hb hP hdisj).val = k :=
  val_edgeMengerFlowOfPaths ..

/-! ### From auxiliary flows to edge-disjoint paths -/

/-- **Integral auxiliary flows carry edge-disjoint paths.** Every integral flow of the edge-Menger
auxiliary network of the bidirected arrow family yields as many pairwise edge-disjoint paths of
`G` as its value, each from a vertex of `A` to a vertex of `B` with no internal vertex in either
set. -/
theorem _root_.TauCeti.Flow.exists_edgeDisjoint_paths_card_eq_val_edgeMenger
    (g : Flow (edgeMengerCapacity (Q := G.BidirectedHom) A B) (inr false) (inr true))
    (hAB : Disjoint A B) :
    ∃ (k : ℕ) (a b : Fin k → V(G)) (P : ∀ i, G.Walk (a i) (b i)), (k : ℤ) = g.val ∧
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v : V(G), (v : α) ∈ (P i).support → v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges := by
  have hcap : ∀ (x y : V(G)) (e : G.BidirectedHom x y),
      edgeMengerCapacity A B (AuxTerminalHom.original e) ≤ (1 : Assignment G.BidirectedHom ℤ) e :=
    fun _ _ e ↦ (edgeMengerCapacity_original e).le
  let f := g.toSetFlow hcap hAB
  obtain ⟨k, a, b, P, hk, hrest⟩ := f.exists_edgeDisjoint_paths_card_eq_val fun _ _ e ↦ f.le_cap e
  exact ⟨k, a, b, P, hk.trans (g.val_toSetFlow hAB hcap), hrest⟩

/-! ### Auxiliary cuts and edge separators -/

/-- An auxiliary cut smaller than the large terminal capacity has capacity equal to the number of
edges of `G` crossing its set of original vertices. -/
theorem arrowSum_edgeMengerCapacity_eq_ncard_edgeCut {S : Finset (V(G) ⊕ Bool)}
    (hsource : inr false ∈ S) (hsink : inr true ∉ S)
    (hsmall : arrowSum (edgeMengerCapacity (Q := G.BidirectedHom) A B) S Sᶜ <
      edgeMengerTerminalCapacity (Q := G.BidirectedHom)) :
    arrowSum (edgeMengerCapacity (Q := G.BidirectedHom) A B) S Sᶜ =
      (G.edgeCut (Subtype.val '' (S.toLeft : Set V(G)))).ncard := by
  rw [arrowSum_edgeMengerCapacity_eq_card_edgeMengerCutArrows hsource hsink hsmall,
    ← arrowSum_one_bidirectedHom, arrowSum_one]
  congr 2
  ext e
  simp

/-- For an auxiliary cut smaller than the large terminal capacity, the edges of `G` crossing its
set of original vertices separate `B` from `A`. -/
theorem isEdgeSetSeparator_edgeCut_of_arrowSum_edgeMengerCapacity_lt
    {S : Finset (V(G) ⊕ Bool)} (hsource : inr false ∈ S) (hsink : inr true ∉ S)
    (hsmall : arrowSum (edgeMengerCapacity (Q := G.BidirectedHom) A B) S Sᶜ <
      edgeMengerTerminalCapacity (Q := G.BidirectedHom)) :
    G.IsEdgeSetSeparator (G.edgeCut (Subtype.val '' (S.toLeft : Set V(G))))
      (Subtype.val '' (A : Set V(G))) (Subtype.val '' (B : Set V(G))) := by
  have hS := isAdmissible_toLeft_of_arrowSum_edgeMengerCapacity_lt hsource hsink hsmall
  refine (G.isEdgeSetSeparator_edgeCut _).anti (Set.image_mono hS.subset) ?_
  rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', hbb'⟩
  exact disjoint_left.1 hS.disjoint hb' (Subtype.ext hbb' ▸ hb)

/-- Every finite set of edges separating `B` from `A` gives an auxiliary source-to-sink cut whose
capacity is at most the number of edges. -/
theorem exists_arrowSum_edgeMengerCapacity_le_card_of_isEdgeSetSeparator (F : Finset β)
    (hF : G.IsEdgeSetSeparator (F : Set β) (Subtype.val '' (A : Set V(G)))
      (Subtype.val '' (B : Set V(G)))) :
    ∃ S : Finset (V(G) ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (edgeMengerCapacity (Q := G.BidirectedHom) A B) S Sᶜ ≤ (#F : ℤ) := by
  -- The source side is a set of vertices containing `A`, avoiding `B`, whose edge cut is deleted.
  obtain ⟨R, hAR, hRB, hRF⟩ := hF.exists_finset_edgeCut_subset
  have hR : TerminalCut.IsAdmissible A B R :=
    TerminalCut.isAdmissible_iff.2 ⟨coe_subset.1 hAR, disjoint_coe.1 hRB⟩
  refine ⟨R.disjSum {false}, by simp, by simp, ?_⟩
  rw [edgeMengerCapacity_def, hR.arrowSum_auxTerminalCapacity, arrowSum_one_bidirectedHom,
    ← Set.ncard_coe_finset F, Nat.cast_le]
  exact Set.ncard_le_ncard hRF F.finite_toSet

end Graph
