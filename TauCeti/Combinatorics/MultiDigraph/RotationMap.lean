/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Basic
public import TauCeti.Combinatorics.MultiDigraph.AdjMatrix

/-!
# The multidigraph of a rotation map

A rotation map `R : V × P → V × P` attaches a set `P` of ports to every vertex and sends each port
to the port at the other end of its edge. `TauCeti.MultiDigraph.ofRotationMap R` is the
multidigraph with one arc for each port `(v, i)`, from `v` to the vertex of `R (v, i)`. Its edge
type is the set of all ports, so that a random rotation map gives a random multidigraph on fixed
vertex and edge types.

Its adjacency matrix is the matrix `TauCeti.adjCount R` of port counts, cast into the coefficients
(`TauCeti.MultiDigraph.adjMatrix_ofRotationMap`). Every vertex has out-degree `|P|`; when `R` is
a permutation the in-degrees are `|P|` too, and the multidigraph is regular
(`TauCeti.MultiDigraph.isRegularOfDegree_ofRotationMap`). When `R` is an involution the
adjacency matrix is symmetric, so the multidigraph represents an undirected multigraph, in which a
loop occupying two ports of `v` is a pair of arcs from `v` to `v`.

## References

* O. Reingold, S. Vadhan, and A. Wigderson, *Entropy waves, the zig-zag graph product,
  and new constant-degree expanders*, Ann. of Math. 155 (2002), §2.1.
-/

public section

open Finset

namespace TauCeti

namespace MultiDigraph

variable {V P : Type*}

/-- The multidigraph of a rotation map `R`: each port `(v, i)` is an arc from `v` to the vertex of
`R (v, i)`. -/
def ofRotationMap (R : V × P → V × P) : MultiDigraph V (V × P) where
  src x := x.1
  tgt x := (R x).1

@[simp]
theorem ofRotationMap_src (R : V × P → V × P) (x : V × P) : (ofRotationMap R).src x = x.1 := (rfl)

@[simp]
theorem ofRotationMap_tgt (R : V × P → V × P) (x : V × P) :
    (ofRotationMap R).tgt x = (R x).1 := (rfl)

variable [Fintype V] [Fintype P] [DecidableEq V]

/-- Every vertex is the source of one arc for each port. -/
@[simp]
theorem outDegree_ofRotationMap (R : V × P → V × P) (v : V) :
    (ofRotationMap R).outDegree v = Fintype.card P := by
  rw [← card_outEdges, ← card_univ]
  exact card_nbij' Prod.snd (fun i ↦ (v, i)) (by simp) (by simp)
    (fun x hx ↦ Prod.ext (by simpa [eq_comm] using hx) rfl) fun _ _ ↦ rfl

/-- For a permutation of the ports, every vertex is the target of one arc for each port. -/
@[simp]
theorem inDegree_ofRotationMap (σ : Equiv.Perm (V × P)) (v : V) :
    (ofRotationMap σ).inDegree v = Fintype.card P := by
  rw [← outDegree_ofRotationMap σ v, ← card_inEdges, ← card_outEdges]
  exact card_equiv σ fun x ↦ by simp

/-- The multidigraph of a permutation of the ports is regular, of degree the number of ports at
each vertex. -/
theorem isRegularOfDegree_ofRotationMap (σ : Equiv.Perm (V × P)) :
    (ofRotationMap σ).IsRegularOfDegree (Fintype.card P) :=
  isRegularOfDegree_iff.2 ⟨outDegree_ofRotationMap σ, inDegree_ofRotationMap σ⟩

/-- The adjacency matrix of the multidigraph of a rotation map is the cast of the matrix of port
counts. -/
@[simp]
theorem adjMatrix_ofRotationMap (S : Type*) [NatCast S] (R : V × P → V × P) :
    (ofRotationMap R).adjMatrix S = (adjCount R).map (Nat.cast : ℕ → S) := by
  ext v w
  rw [adjMatrix_apply, Matrix.map_apply, adjCount_apply]
  congr 1
  refine (card_nbij' (fun i ↦ (v, i)) Prod.snd ?_ ?_ ?_ ?_).symm <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn, Set.RightInvOn, eq_comm]

/-- Over `ℕ`, the adjacency matrix of the multidigraph of a rotation map is the matrix of port
counts. The simp priority is high so that no cast from `ℕ` to `ℕ` is introduced. -/
@[simp high]
theorem adjMatrix_nat_ofRotationMap (R : V × P → V × P) :
    (ofRotationMap R).adjMatrix ℕ = adjCount R := by
  ext v w
  rw [adjMatrix_ofRotationMap, Matrix.map_apply, Nat.cast_id]

/-- The multidigraph of an involutive rotation map has a symmetric adjacency matrix. -/
theorem isSymm_adjMatrix_ofRotationMap (S : Type*) [NatCast S] {R : V × P → V × P}
    (hR : Function.Involutive R) : ((ofRotationMap R).adjMatrix S).IsSymm := by
  rw [adjMatrix_ofRotationMap]
  exact (isSymm_adjCount hR).map _

variable (R : V × P → V × P)

/-- The outgoing neighbours are the distinct destinations of the ports based in `S`. -/
theorem outNeighborFinset_ofRotationMap (S : Finset V) :
    (ofRotationMap R).outNeighborFinset S = (S ×ˢ univ).image (fun p ↦ (R p).1) := by
  ext
  simp

/-- The arcs from `S` to `T` are precisely the ports based in `S` sent to ports based in `T`. -/
theorem interedges_ofRotationMap (S T : Finset V) :
    (ofRotationMap R).interedges S T = {p ∈ S ×ˢ (univ : Finset P) | (R p).1 ∈ T} := by
  ext
  simp

/-- For an involution, discarding the vertices of `S` outside its out-neighbourhood
preserves every internal arc. Reversing an internal arc witnesses that its source
is itself a neighbour. -/
theorem interedges_inter_outNeighborFinset_ofRotationMap (hR : Function.Involutive R)
    (S : Finset V) :
    let G := ofRotationMap R
    G.interedges (G.outNeighborFinset S ∩ S) (G.outNeighborFinset S ∩ S) = G.interedges S S := by
  dsimp only
  apply Subset.antisymm (interedges_mono inter_subset_right inter_subset_right)
  intro p hp
  rw [mem_interedges] at hp ⊢
  refine ⟨mem_inter.mpr ⟨mem_outNeighborFinset.mpr ⟨R p, ?_, ?_⟩, hp.1⟩,
    mem_inter.mpr ⟨mem_outNeighborFinset.mpr ⟨p, hp.1, rfl⟩, hp.2⟩⟩
  · simpa only [ofRotationMap_src, ofRotationMap_tgt] using hp.2
  · rw [ofRotationMap_tgt, hR p, ofRotationMap_src]

end MultiDigraph

end TauCeti
