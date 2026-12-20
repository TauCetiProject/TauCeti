/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# The image of the adjacency spectrum under a ring homomorphism

The adjacency spectrum of a finite graph is a multiset of real numbers. A ring homomorphism from
`ℝ` to an integral domain `R`, such as the inclusion in the complex numbers, carries it to the
multiset of roots of the characteristic polynomial of the adjacency matrix over `R`.

## Main results

* `SimpleGraph.map_adjSpectrum_eq_roots`: `G.adjSpectrum.map f = (G.adjMatrix R).charpoly.roots`.
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The image of the adjacency spectrum in an integral domain `R` under a ring homomorphism `ℝ → R`
is the multiset of roots of the characteristic polynomial of the adjacency matrix over `R`. -/
theorem map_adjSpectrum_eq_roots {R : Type*} [CommRing R] [IsDomain R] (f : ℝ →+* R) :
    G.adjSpectrum.map f = (G.adjMatrix R).charpoly.roots := by
  rw [← G.adjMatrix_map f, Matrix.charpoly_map, charpoly_adjMatrix_eq_prod,
    Polynomial.map_multiset_prod, Multiset.map_map,
    ← roots_multiset_prod_X_sub_C (G.adjSpectrum.map f), Multiset.map_map]
  simp

end SimpleGraph
