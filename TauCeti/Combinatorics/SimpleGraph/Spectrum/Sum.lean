/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Sum
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block

/-!
# Spectra of disjoint unions and of connected components

The adjacency matrix `A`, the degree matrix `D`, the Laplacian `L = D - A` and the signless
Laplacian `Q = D + A` of a disjoint union `G ⊕g H` are block diagonal, with the matrices of `G`
and `H` as blocks. Over a commutative ring the characteristic polynomial of each of `A`, `L`, `Q`
is therefore the product of those of the summands, and each of the three real spectra of
`G ⊕g H` is the multiset sum of the spectra of `G` and `H`.

More generally, every finite graph is the disjoint union of the subgraphs induced on its
connected components: the three matrices have no entries between different components, and their
diagonal blocks are the matrices of the induced subgraphs `G.induce c.supp`. So the characteristic
polynomials are products over the connected components, and the spectra are sums.

Isomorphic graphs have the same characteristic polynomial over every commutative ring
(`SimpleGraph.Iso.charpoly_adjMatrix_eq`); for the three spectra see
`SimpleGraph.Iso.adjSpectrum_eq`, `SimpleGraph.Iso.lapSpectrum_eq` and
`SimpleGraph.Iso.signlessLapSpectrum_eq`. The converse fails: the star `K_{1,4}` and the disjoint
union of a `4`-cycle and a vertex have the adjacency spectrum `2, 0, 0, 0, -2`.

The statements take an arbitrary decidability instance for the adjacency relation of `G ⊕g H`
and arbitrary `Fintype` and decidability instances for the components, so that they apply to
whichever instances a use site has.

## Main results

* `SimpleGraph.adjMatrix_sum`, `SimpleGraph.degMatrix_sum`, `SimpleGraph.lapMatrix_sum`,
  `SimpleGraph.signlessLapMatrix_sum`: the matrices of `G ⊕g H` are block diagonal.
* `SimpleGraph.charpoly_adjMatrix_sum`, `SimpleGraph.charpoly_lapMatrix_sum`,
  `SimpleGraph.charpoly_signlessLapMatrix_sum`: the characteristic polynomials multiply.
* `SimpleGraph.adjSpectrum_sum`, `SimpleGraph.lapSpectrum_sum`,
  `SimpleGraph.signlessLapSpectrum_sum`: the spectra of `G ⊕g H` are the sums of the spectra.
* `SimpleGraph.Iso.charpoly_adjMatrix_eq`: isomorphic graphs have the same characteristic
  polynomial.
* `SimpleGraph.charpoly_adjMatrix_eq_prod_connectedComponent`,
  `SimpleGraph.charpoly_lapMatrix_eq_prod_connectedComponent`,
  `SimpleGraph.charpoly_signlessLapMatrix_eq_prod_connectedComponent`: the characteristic
  polynomials are the products over the connected components.
* `SimpleGraph.adjSpectrum_eq_sum_connectedComponent`,
  `SimpleGraph.lapSpectrum_eq_sum_connectedComponent`,
  `SimpleGraph.signlessLapSpectrum_eq_sum_connectedComponent`: the spectra are the sums over the
  connected components.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 1.3.6, p. 7, and §1.3.7, p. 7.

The statements and the proofs for disjoint unions are adapted from B. Braams, `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT), `ASGT/GraphSpectra/SpectralTheory.lean`
(`adjSpectrum_sum`, `charpoly_adjMatrix_sum`, `Iso.charpoly_adjMatrix_eq`,
`adjSpectrum_eq_sum_connectedComponent`); the proofs for components go through
`Matrix.charpoly_eq_prod_toSquareBlock` in place of an auxiliary linear order on the components.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-! ### Disjoint unions -/

section Sum

variable [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]

/-- The adjacency matrix of a disjoint union is block diagonal. -/
theorem adjMatrix_sum (R : Type*) [Zero R] [One R] :
    (G ⊕g H).adjMatrix R = fromBlocks (G.adjMatrix R) 0 0 (H.adjMatrix R) := by
  ext (i | i) (j | j) <;> simp [adjMatrix_apply]

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The degree matrix of a disjoint union is block diagonal. -/
theorem degMatrix_sum (R : Type*) [AddMonoidWithOne R] :
    (G ⊕g H).degMatrix R = fromBlocks (G.degMatrix R) 0 0 (H.degMatrix R) := by
  ext (i | i) (j | j) <;> simp [degMatrix, diagonal_apply]

/-- The Laplacian of a disjoint union is block diagonal. -/
theorem lapMatrix_sum (R : Type*) [AddGroupWithOne R] :
    (G ⊕g H).lapMatrix R = fromBlocks (G.lapMatrix R) 0 0 (H.lapMatrix R) := by
  rw [lapMatrix, adjMatrix_sum, degMatrix_sum, lapMatrix, lapMatrix]
  ext (i | i) (j | j) <;> simp

/-- The signless Laplacian of a disjoint union is block diagonal. -/
theorem signlessLapMatrix_sum (R : Type*) [AddMonoidWithOne R] :
    (G ⊕g H).signlessLapMatrix R =
      fromBlocks (G.signlessLapMatrix R) 0 0 (H.signlessLapMatrix R) := by
  simp only [signlessLapMatrix_def, adjMatrix_sum, degMatrix_sum, fromBlocks_add, add_zero]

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

/-- The adjacency spectrum of a disjoint union is the sum of the adjacency spectra. -/
theorem adjSpectrum_sum : (G ⊕g H).adjSpectrum = G.adjSpectrum + H.adjSpectrum := by
  simp only [adjSpectrum_eq_roots_charpoly, charpoly_adjMatrix_sum]
  exact roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero

/-- The Laplacian spectrum of a disjoint union is the sum of the Laplacian spectra. -/
theorem lapSpectrum_sum : (G ⊕g H).lapSpectrum = G.lapSpectrum + H.lapSpectrum := by
  simp only [lapSpectrum_eq_roots_charpoly, charpoly_lapMatrix_sum]
  exact roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero

/-- The signless Laplacian spectrum of a disjoint union is the sum of the signless Laplacian
spectra. -/
theorem signlessLapSpectrum_sum :
    (G ⊕g H).signlessLapSpectrum = G.signlessLapSpectrum + H.signlessLapSpectrum := by
  simp only [signlessLapSpectrum_eq_roots_charpoly, charpoly_signlessLapMatrix_sum]
  exact roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero

end Sum

/-! ### Isomorphic graphs -/

variable {G H} in
/-- Isomorphic graphs have the same characteristic polynomial of the adjacency matrix, over any
commutative ring. -/
theorem Iso.charpoly_adjMatrix_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (R : Type*) [CommRing R] (e : G ≃g H) :
    (G.adjMatrix R).charpoly = (H.adjMatrix R).charpoly := by
  rw [← e.reindex_adjMatrix R, charpoly_reindex]

/-! ### Connected components -/

section ConnectedComponent

/-- The degree of a vertex in the subgraph induced on its connected component is its degree in the
graph. -/
theorem ConnectedComponent.degree_induce_supp {G : SimpleGraph V} (c : G.ConnectedComponent)
    (v : c.supp) [Fintype (G.neighborSet v)] [Fintype ((G.induce c.supp).neighborSet v)] :
    (G.induce c.supp).degree v = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun w ↦ ⟨w.val.val, w.property⟩
      invFun := fun w ↦ ⟨⟨w.val, (c.mem_supp_congr_adj w.property).mp v.property⟩, w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The adjacency matrix has no entries between different connected components. -/
theorem adjMatrix_apply_eq_zero_of_connectedComponentMk_ne [DecidableRel G.Adj] (R : Type*)
    [Zero R] [One R] {v w : V} (h : G.connectedComponentMk v ≠ G.connectedComponentMk w) :
    G.adjMatrix R v w = 0 := by
  rw [adjMatrix_apply, ite_eq_right]
  exact fun hvw ↦ (h (ConnectedComponent.connectedComponentMk_eq_of_adj hvw)).elim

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

/-- The principal submatrix of the degree matrix on a connected component is the degree matrix of
the induced subgraph. -/
theorem ConnectedComponent.submatrix_degMatrix_induce_supp (R : Type*) [AddMonoidWithOne R]
    (c : G.ConnectedComponent) :
    (G.degMatrix R).submatrix ((↑) : c.supp → V) (↑) = (G.induce c.supp).degMatrix R := by
  ext v w
  simp [degMatrix, diagonal_apply, Subtype.ext_iff, c.degree_induce_supp]

variable [Fintype G.ConnectedComponent]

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

/-- The roots of a product of characteristic polynomials over a domain are the sum of the roots
of the factors. -/
private theorem roots_prod_charpoly {ι R : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (A : ∀ i, Matrix (n i) (n i) R) :
    (∏ i ∈ s, (A i).charpoly).roots = ∑ i ∈ s, (A i).charpoly.roots :=
  roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (charpoly_monic _).ne_zero)

/-- The adjacency spectrum is the sum over the connected components of the adjacency spectra of
the induced subgraphs. -/
theorem adjSpectrum_eq_sum_connectedComponent :
    G.adjSpectrum = ∑ c : G.ConnectedComponent, (G.induce c.supp).adjSpectrum := by
  simp only [adjSpectrum_eq_roots_charpoly]
  rw [charpoly_adjMatrix_eq_prod_connectedComponent, roots_prod_charpoly]

/-- The Laplacian spectrum is the sum over the connected components of the Laplacian spectra of
the induced subgraphs. -/
theorem lapSpectrum_eq_sum_connectedComponent :
    G.lapSpectrum = ∑ c : G.ConnectedComponent, (G.induce c.supp).lapSpectrum := by
  simp only [lapSpectrum_eq_roots_charpoly]
  rw [charpoly_lapMatrix_eq_prod_connectedComponent, roots_prod_charpoly]

/-- The signless Laplacian spectrum is the sum over the connected components of the signless
Laplacian spectra of the induced subgraphs. -/
theorem signlessLapSpectrum_eq_sum_connectedComponent :
    G.signlessLapSpectrum =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).signlessLapSpectrum := by
  simp only [signlessLapSpectrum_eq_roots_charpoly]
  rw [charpoly_signlessLapMatrix_eq_prod_connectedComponent, roots_prod_charpoly]

end ConnectedComponent

end SimpleGraph
