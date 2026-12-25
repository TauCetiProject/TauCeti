/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block

/-!
# Characteristic polynomials of disjoint unions and connected components

The adjacency, Laplacian and signless Laplacian characteristic polynomials multiply under
disjoint union and factor over the subgraphs induced on connected components. Isomorphic graphs
have the same adjacency characteristic polynomial, and so do a graph and the subgraph induced on
the image of an embedding of it. These identities hold over any commutative ring and supply the
algebraic decompositions used for graph spectra.

The disjoint-union and isomorphism proofs are adapted from B. Braams, `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT), `ASGT/GraphSpectra/SpectralTheory.lean`
(`charpoly_adjMatrix_sum`, `Iso.charpoly_adjMatrix_eq`). See A. E. Brouwer and W. H. Haemers,
*Spectra of Graphs*, Springer Universitext (2012), Proposition 1.3.6 and §1.3.7, p. 7.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

section Sum

variable [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The characteristic polynomial of the adjacency matrix of a disjoint union is the product of
those of the summands, over any commutative ring. -/
theorem charpoly_adjMatrix_sum (R : Type*) [CommRing R] :
    ((G ⊕g H).adjMatrix R).charpoly = (G.adjMatrix R).charpoly * (H.adjMatrix R).charpoly := by
  rw [adjMatrix_sum, charpoly_fromBlocks_zero₁₂]

/-- The characteristic polynomial of the Laplacian of a disjoint union is the product of those of
the summands, over any commutative ring. -/
theorem charpoly_lapMatrix_sum (R : Type*) [CommRing R] :
    ((G ⊕g H).lapMatrix R).charpoly = (G.lapMatrix R).charpoly * (H.lapMatrix R).charpoly := by
  rw [lapMatrix_sum, charpoly_fromBlocks_zero₁₂]

/-- The characteristic polynomial of the signless Laplacian of a disjoint union is the product of
those of the summands, over any commutative ring. -/
theorem charpoly_signlessLapMatrix_sum (R : Type*) [CommRing R] :
    ((G ⊕g H).signlessLapMatrix R).charpoly =
      (G.signlessLapMatrix R).charpoly * (H.signlessLapMatrix R).charpoly := by
  rw [signlessLapMatrix_sum, charpoly_fromBlocks_zero₁₂]

end Sum

variable {G H} in
/-- Isomorphic graphs have the same characteristic polynomial of the adjacency matrix, over any
commutative ring. -/
theorem Iso.charpoly_adjMatrix_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (R : Type*) [CommRing R] (e : G ≃g H) :
    (G.adjMatrix R).charpoly = (H.adjMatrix R).charpoly := by
  rw [← e.reindex_adjMatrix R, charpoly_reindex]

variable {G H} in
/-- An embedding `f` of `H` into `G` identifies `H` with the subgraph of `G` induced on the range
of `f`, so the two have the same characteristic polynomial of the adjacency matrix, over any
commutative ring. The range is given as a set `s` with `Set.range f = s`, so that the induced
graph may be stated on whatever description of the vertex set is at hand. -/
theorem Embedding.charpoly_adjMatrix_induce_of_range_eq [Fintype W] [DecidableEq V]
    [DecidableEq W] [DecidableRel H.Adj] (R : Type*) [CommRing R] (f : H ↪g G) {s : Set V}
    [Fintype s] [DecidableRel (G.induce s).Adj] (hs : Set.range f = s) :
    ((G.induce s).adjMatrix R).charpoly = (H.adjMatrix R).charpoly := by
  subst hs
  convert (Iso.charpoly_adjMatrix_eq R f.isoInduceRange).symm

section ConnectedComponent

variable [Fintype V] [DecidableEq V]

/-- A matrix with no entries between different connected components has as characteristic
polynomial the product of those of its principal submatrices on the components. -/
private theorem charpoly_eq_prod_connectedComponent [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] {R : Type*} [CommRing R] (M : Matrix V V R)
    (hM : ∀ v w, G.connectedComponentMk v ≠ G.connectedComponentMk w → M v w = 0) :
    M.charpoly =
      ∏ c : G.ConnectedComponent, (M.submatrix ((↑) : c.supp → V) (↑)).charpoly := by
  classical
  rw [charpoly_eq_prod_toSquareBlock M hM]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  congr!

variable [DecidableRel G.Adj] [∀ c : G.ConnectedComponent, Fintype c.supp]
  [∀ c : G.ConnectedComponent, DecidableRel (G.induce c.supp).Adj]
  [Fintype G.ConnectedComponent]

/-- The characteristic polynomial of the adjacency matrix is the product over the connected
components of those of the induced subgraphs, over any commutative ring. -/
theorem charpoly_adjMatrix_eq_prod_connectedComponent (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      ∏ c : G.ConnectedComponent, ((G.induce c.supp).adjMatrix R).charpoly := by
  rw [G.charpoly_eq_prod_connectedComponent _ fun _ _ ↦
    G.adjMatrix_apply_eq_zero_of_connectedComponentMk_ne R]
  simp only [submatrix_adjMatrix_induce]

/-- The characteristic polynomial of the Laplacian is the product over the connected components
of those of the induced subgraphs, over any commutative ring. -/
theorem charpoly_lapMatrix_eq_prod_connectedComponent (R : Type*) [CommRing R] :
    (G.lapMatrix R).charpoly =
      ∏ c : G.ConnectedComponent, ((G.induce c.supp).lapMatrix R).charpoly := by
  have hM (v w : V) (h : G.connectedComponentMk v ≠ G.connectedComponentMk w) :
      G.lapMatrix R v w = 0 := by
    rw [lapMatrix, Matrix.sub_apply, G.adjMatrix_apply_eq_zero_of_connectedComponentMk_ne R h,
      sub_zero, degMatrix, diagonal_apply_ne _ fun hvw ↦ h (congrArg _ hvw)]
  rw [G.charpoly_eq_prod_connectedComponent _ hM]
  simp only [lapMatrix, submatrix_sub, Pi.sub_apply, submatrix_adjMatrix_induce,
    ConnectedComponent.submatrix_degMatrix_induce_supp]

/-- The characteristic polynomial of the signless Laplacian is the product over the connected
components of those of the induced subgraphs, over any commutative ring. -/
theorem charpoly_signlessLapMatrix_eq_prod_connectedComponent (R : Type*) [CommRing R] :
    (G.signlessLapMatrix R).charpoly =
      ∏ c : G.ConnectedComponent, ((G.induce c.supp).signlessLapMatrix R).charpoly := by
  have hM (v w : V) (h : G.connectedComponentMk v ≠ G.connectedComponentMk w) :
      G.signlessLapMatrix R v w = 0 := by
    rw [signlessLapMatrix_def, Matrix.add_apply,
      G.adjMatrix_apply_eq_zero_of_connectedComponentMk_ne R h, add_zero, degMatrix,
      diagonal_apply_ne _ fun hvw ↦ h (congrArg _ hvw)]
  rw [G.charpoly_eq_prod_connectedComponent _ hM]
  simp only [signlessLapMatrix_def, submatrix_add, Pi.add_apply, submatrix_adjMatrix_induce,
    ConnectedComponent.submatrix_degMatrix_induce_supp]

end ConnectedComponent

end SimpleGraph
