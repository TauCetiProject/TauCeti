/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.Combinatorics.Graph.Serre.MergeParallel
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import TauCeti.Combinatorics.Tiling.Rectangle.Connected
import TauCeti.Combinatorics.Tiling.Rectangle.SpanningTree

/-!
# The Smith multigraph of a rectangle tiling

The Smith multigraph of a tiling of a rectangle has the horizontal segments of the tiling as its
vertices and one edge for each tile, from the segment carrying the top of the tile to the segment
carrying its bottom. Several tiles between the same two segments give parallel edges. The Smith
network `TauCeti.RectTiling.smithNetwork` merges these into one edge and adds their conductances.

The number `C` of spanning trees of the Smith multigraph is the scale of Brooks, Smith, Stone and
Tutte: a squared rectangle of width `C` has sides that are integers. This file identifies `C` with
the total weight of the spanning trees of the Smith network, which is what the theory of electrical
networks computes. A spanning tree of the network of weight `w` lies below exactly `w` spanning
trees of the multigraph, one for each choice of a square over each of its edges. The integrality
theorem for squared rectangles is then a statement about the number of spanning trees of the
multigraph.

## Main definitions

* `TauCeti.RectTiling.smithMultigraph`: the Smith multigraph of a tiling.

## Main results

* `TauCeti.RectTiling.sum_prod_ofEndsEdges_smithMultigraph`: for tiles of any shape, the spanning
  trees of the Smith multigraph, weighted by the aspect ratios of their tiles, and those of the
  Smith network, weighted by their conductances, have the same total weight.
* `TauCeti.RectTiling.card_spanningTree_smithMultigraph`: for a tiling by squares, the total weight
  of the spanning trees of the Smith network is the number of spanning trees of the multigraph.
* `TauCeti.RectTiling.card_spanningTree_smithMultigraph_image_eq`: for a tiling by squares, the
  weight of a single spanning tree of the network is the number of spanning trees of the multigraph
  over it.
* `TauCeti.RectTiling.exists_nat_mul_card_spanningTree_smithMultigraph_eq`: the **integrality
  theorem** of Brooks, Smith, Stone and Tutte. A squared rectangle, scaled so that its width is the
  number of spanning trees of its Smith multigraph, has an integer height and squares of integer
  sides.
* `TauCeti.RectTiling.smithMultigraph_connected`: the Smith multigraph is connected.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, §1.1, p. 313, for the network of a tiling, and
  (2.13), p. 316, and §3.1 and (3.13), p. 318, for the number `C` of its spanning trees.
-/

public section

open Finset SimpleGraph

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι)

/-- The Smith multigraph of a tiling. Its vertices are the horizontal segments, and each tile is an
edge from the segment above it to the segment below it. -/
abbrev smithMultigraph : SerreGraph :=
  SerreGraph.ofEnds D.topOf D.bottomOf

variable [Fintype ι] [Fintype D.smithNetwork.graph.edgeSet]

/-- **Merging parallel wires.** The spanning trees of the Smith multigraph, each weighted by the
product of the ratios of width to height of its tiles, have the same total weight as the spanning
trees of the Smith network, each weighted by the product of the conductances of its edges. -/
theorem sum_prod_ofEndsEdges_smithMultigraph [Fintype D.smithMultigraph.SpanningTree] :
    ∑ T : D.smithMultigraph.SpanningTree, ∏ i ∈ T.ofEndsEdges, D.a i / D.b i =
      ∑ F ∈ D.smithNetwork.graph.spanningTrees, forestWeight D.smithNetwork.edgeCond F := by
  simp_rw [forestWeight_def, ← aspectRatio_apply, edgeCond_smithNetwork]
  exact SerreGraph.sum_prod_ofEndsEdges D.aspectRatio fun i _ => D.smithNetwork_adj_topOf_bottomOf i

/-- **The spanning trees over a tree of the network.** For a tiling by squares, the weight of a
spanning tree `F` of the Smith network, the product of the conductances of its edges, is the number
of spanning trees of the Smith multigraph whose squares join the pairs of segments in `F`. -/
theorem card_spanningTree_smithMultigraph_image_eq (hsq : ∀ i, D.a i = D.b i)
    {F : Finset (Sym2 D.SmithVertex)} (hF : F ∈ D.smithNetwork.graph.spanningTrees) :
    (Nat.card {T : D.smithMultigraph.SpanningTree //
      T.ofEndsEdges.image (fun i => s(D.topOf i, D.bottomOf i)) = F} : ℝ) =
      forestWeight D.smithNetwork.edgeCond F := by
  have := Fintype.ofFinite D.smithMultigraph.SpanningTree
  have hF' := mem_spanningTrees.1 hF
  simp_rw [forestWeight_def, edgeCond_smithNetwork]
  rw [← SerreGraph.sum_prod_ofEndsEdges_image_eq D.aspectRatio hF'.2 fun e he =>
    D.smithNetwork.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (hF'.1 he))]
  simp [hsq, (D.b_pos _).ne', Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **The number of spanning trees of the Smith multigraph.** For a tiling by squares, the total
weight of the spanning trees of the Smith network is the number of spanning trees of the multigraph
with one edge for each square. -/
theorem card_spanningTree_smithMultigraph (hsq : ∀ i, D.a i = D.b i) :
    (Nat.card D.smithMultigraph.SpanningTree : ℝ) =
      ∑ F ∈ D.smithNetwork.graph.spanningTrees, forestWeight D.smithNetwork.edgeCond F := by
  have := Fintype.ofFinite D.smithMultigraph.SpanningTree
  rw [← sum_prod_ofEndsEdges_smithMultigraph]
  simp [hsq, (D.b_pos _).ne']

omit [Fintype ι] [Fintype D.smithNetwork.graph.edgeSet] in
/-- **Integrality** (Brooks, Smith, Stone and Tutte). For a tiling by finitely many squares, let `C`
be the number of spanning trees of the Smith multigraph, which has one edge for each square. Then
`C` is positive, and once the rectangle is scaled to have width `C`, its height and the sides of all
squares are integers: `H C = n W` and `a i C = m W` for natural numbers `n` and `m`. -/
theorem exists_nat_mul_card_spanningTree_smithMultigraph_eq [Finite ι]
    (hsq : ∀ i, D.a i = D.b i) :
    0 < Nat.card D.smithMultigraph.SpanningTree ∧
      (∃ n : ℕ, D.H * Nat.card D.smithMultigraph.SpanningTree = n * D.W) ∧
      ∀ i, ∃ m : ℕ, D.a i * Nat.card D.smithMultigraph.SpanningTree = m * D.W := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨C, hC0, hC, hH, ha⟩ := D.exists_nat_mul_eq_of_squares hsq
  rw [← D.card_spanningTree_smithMultigraph hsq, Nat.cast_inj] at hC
  subst hC
  exact ⟨hC0, hH, ha⟩

omit [Fintype ι] [Fintype D.smithNetwork.graph.edgeSet] in
/-- The Smith multigraph of a finite tiling is connected. -/
theorem smithMultigraph_connected [Finite ι] : D.smithMultigraph.Connected := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite D.smithMultigraph.SpanningTree
  have h := D.smithNetwork.sum_forestWeight_edgeCond_pos_iff.2 D.smithNetwork_connected
  rw [← sum_prod_ofEndsEdges_smithMultigraph] at h
  obtain ⟨T, -⟩ := nonempty_of_sum_ne_zero h.ne'
  exact D.smithMultigraph.nonempty_spanningTree_iff.1 ⟨T⟩

end RectTiling

end TauCeti
