/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.Charpoly.Sum
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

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

The matrix and characteristic-polynomial identities are provided by
`TauCeti.Combinatorics.SimpleGraph.Charpoly.Sum`.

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
* `SimpleGraph.lapSpectrum_eq_add_induce_compl`: if no edge joins `s` to `sᶜ`, the Laplacian
  spectrum is the sum of those of the subgraphs induced on `s` and `sᶜ`; in particular
  (`SimpleGraph.lapSpectrum_eq_cons_of_forall_not_adj`) deleting an isolated vertex removes one
  eigenvalue `0`.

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

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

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

/-! ### Connected components -/

section ConnectedComponent

variable [Fintype V] [DecidableEq V]

variable [DecidableRel G.Adj] [∀ c : G.ConnectedComponent, Fintype c.supp]
  [∀ c : G.ConnectedComponent, DecidableRel (G.induce c.supp).Adj]

variable [Fintype G.ConnectedComponent]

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

/-! ### Splitting off a set of vertices -/

section Split

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- If no edge joins a set `s` of vertices to its complement, the Laplacian spectrum is the sum of
the Laplacian spectra of the subgraphs induced on `s` and on `sᶜ`. -/
theorem lapSpectrum_eq_add_induce_compl (s : Set V) [DecidablePred (· ∈ s)]
    [DecidableRel (G.induce s).Adj] [DecidableRel (G.induce sᶜ).Adj]
    (h : ∀ a ∈ s, ∀ b ∉ s, ¬G.Adj a b) :
    G.lapSpectrum = (G.induce s).lapSpectrum + (G.induce sᶜ).lapSpectrum := by
  classical
  let e : G.induce s ⊕g G.induce sᶜ ≃g G :=
    { toEquiv := Equiv.Set.sumCompl s
      map_rel_iff' := by
        rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩)
        · simp
        · simpa using h a ha b hb
        · simpa using fun hab ↦ h b hb a ha hab.symm
        · simp }
  rw [← e.lapSpectrum_eq, lapSpectrum_sum]

/-- Deleting an isolated vertex removes one eigenvalue `0` from the Laplacian spectrum. -/
theorem lapSpectrum_eq_cons_of_forall_not_adj {x : V} (hx : ∀ y, ¬G.Adj x y) :
    G.lapSpectrum = 0 ::ₘ (G.induce {x}ᶜ).lapSpectrum := by
  classical
  have h1 : (G.induce ({x}ᶜᶜ : Set V)).lapSpectrum = {0} := by
    have hc : Fintype.card ({x}ᶜᶜ : Set V) = 1 := by simp
    rw [← Multiset.replicate_one, Multiset.eq_replicate, card_lapSpectrum, hc]
    refine ⟨rfl, fun b hb ↦ ?_⟩
    rw [lapSpectrum_eq_map_lapEigenvalues, Multiset.mem_map] at hb
    obtain ⟨i, -, rfl⟩ := hb
    exact lapEigenvalues_eq_zero_of_add_one_eq _ (by have := i.isLt; omega)
  rw [G.lapSpectrum_eq_add_induce_compl {x}ᶜ fun a _ b hb hab ↦
    hx a ((Set.mem_singleton_iff.1 (Set.notMem_compl_iff.1 hb)) ▸ hab).symm, h1,
    add_comm, Multiset.singleton_add]

end Split

end SimpleGraph
