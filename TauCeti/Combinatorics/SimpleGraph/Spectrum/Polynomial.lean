/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Polynomials in the adjacency matrix

For a real polynomial `p` and the real adjacency matrix `A` of a finite simple graph, the matrix
`p(A)` is determined by the values of `p` on the adjacency spectrum: its trace is the sum of
`p(θ)` over the spectrum, with multiplicity, and `p(A) = 0` exactly when `p` vanishes at every
adjacency eigenvalue.

## Main results

* `SimpleGraph.trace_aeval_adjMatrix`: `tr p(A) = ∑ p(θ)` over the adjacency spectrum.
* `SimpleGraph.aeval_adjMatrix_eq_zero_iff`: `p(A) = 0` if and only if `p` vanishes on the
  adjacency spectrum.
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

/-- A real polynomial vanishes at the adjacency matrix exactly when it vanishes on the adjacency
spectrum. -/
theorem aeval_adjMatrix_eq_zero_iff (p : ℝ[X]) :
    aeval (G.adjMatrix ℝ) p = 0 ↔ ∀ θ ∈ G.adjSpectrum, p.eval θ = 0 := by
  -- continuous functional calculus: `p(A) = 0` iff `p` vanishes on `spectrum ℝ A`
  have hA : IsSelfAdjoint (G.adjMatrix ℝ) := G.isHermitian_adjMatrix ℝ
  rw [← cfc_polynomial (ha := hA) p (G.adjMatrix ℝ),
    ← cfc_zero ℝ (G.adjMatrix ℝ),
    cfc_eq_cfc_iff_eqOn]
  simp only [Set.EqOn, Pi.zero_apply, mem_adjSpectrum_iff]

end SimpleGraph
