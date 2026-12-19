/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BoxProd
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Complement
import TauCeti.LinearAlgebra.Matrix.Kronecker.KroneckerSum

/-!
# The adjacency spectrum of a box product

The adjacency matrix of the box (Cartesian) product `G □ H` of two finite graphs is the Kronecker
sum `A(G) ⊗ I + I ⊗ A(H)` (`SimpleGraph.adjMatrix_boxProd`). Its characteristic polynomial is
therefore the product of the `X - (θ + η)` over the pairs of an adjacency eigenvalue `θ` of `G`
and an adjacency eigenvalue `η` of `H`, counted with multiplicity
(`Matrix.charpoly_kronecker_one_add_one_kronecker_of_splits`), so the adjacency spectrum of
`G □ H` is the multiset of these pairwise sums. This is the additive counterpart of
`SimpleGraph.adjSpectrum_tensorProd`; it computes the spectra of graphs built from box products,
such as the Hamming graphs, the rook's graphs and the grids. For a box product with the complete
graph `K_q` (`q ≥ 1`), whose spectrum is `q - 1, (-1)^(q - 1)` (`SimpleGraph.adjSpectrum_top`),
this is the
spectrum of `G` shifted by `q - 1` together with `q - 1` copies of it shifted by `-1`.

The statements take an arbitrary decidability instance for the adjacency relation of `G □ H`, so
that they apply to whichever instance a use site has.

## Main results

* `SimpleGraph.adjSpectrum_boxProd`: the adjacency spectrum of `G □ H` is the multiset of the
  sums `θ + η` of an adjacency eigenvalue `θ` of `G` and an adjacency eigenvalue `η` of `H`.
* `SimpleGraph.adjSpectrum_boxProd_top`: the adjacency spectrum of `G □ K_q`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.6,
  p. 10.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Spectrum of the box product.** The adjacency spectrum of the box (Cartesian) product of two
finite graphs is the multiset of the sums `θ + η` of an adjacency eigenvalue `θ` of `G` and an
adjacency eigenvalue `η` of `H`, counted with multiplicity. -/
theorem adjSpectrum_boxProd [DecidableRel (G □ H).Adj] :
    (G □ H).adjSpectrum = (G.adjSpectrum ×ˢ H.adjSpectrum).map fun p ↦ p.1 + p.2 := by
  rw [adjSpectrum_eq_roots_charpoly, adjMatrix_boxProd,
    charpoly_kronecker_one_add_one_kronecker_of_splits
      (G.isHermitian_adjMatrix ℝ).splits_charpoly (H.isHermitian_adjMatrix ℝ).splits_charpoly,
    roots_multiset_prod_X_sub_C, ← adjSpectrum_eq_roots_charpoly, ← adjSpectrum_eq_roots_charpoly]

/-- **Spectrum of a box product with a complete graph.** If `W` has `q ≥ 1` elements, the
adjacency spectrum of `G □ K_q` is the adjacency spectrum of `G` shifted by `q - 1`, together
with `q - 1` copies of the adjacency spectrum of `G` shifted by `-1`. -/
theorem adjSpectrum_boxProd_top [Nonempty W] [DecidableRel (G □ (⊤ : SimpleGraph W)).Adj] :
    (G □ (⊤ : SimpleGraph W)).adjSpectrum =
      G.adjSpectrum.map (· + ((Fintype.card W : ℝ) - 1)) +
        (Fintype.card W - 1) • G.adjSpectrum.map (· - 1) := by
  rw [adjSpectrum_boxProd, adjSpectrum_top, Multiset.product_cons, Multiset.map_add,
    Multiset.map_map]
  congr 1
  induction Fintype.card W - 1 with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.product_cons, Multiset.map_add, Multiset.map_map, ih,
      succ_nsmul']
    simp [sub_eq_add_neg]

end SimpleGraph
