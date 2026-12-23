/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Polynomials in the adjacency matrix

For a real polynomial `p` and the real adjacency matrix `A` of a finite simple graph, the trace of
`p(A)` is the sum of `p(θ)` over the adjacency spectrum, with multiplicity.

## Main results

* `SimpleGraph.trace_aeval_adjMatrix`: `tr p(A) = ∑ p(θ)` over the adjacency spectrum.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The trace of `p(A)` is the sum of `p(θ)` over the adjacency spectrum, with multiplicity. -/
theorem trace_aeval_adjMatrix (p : ℝ[X]) :
    (aeval (G.adjMatrix ℝ) p).trace = (G.adjSpectrum.map p.eval).sum := by
  rw [trace_aeval_eq_sum_roots_charpoly_of_splits (G.isHermitian_adjMatrix ℝ).splits_charpoly,
    ← adjSpectrum_eq_roots_charpoly]

end SimpleGraph
