/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Irreducibility of the adjacency matrix

A nonnegative square matrix is irreducible (Mathlib's `Matrix.IsIrreducible`) when the directed
graph of its positive entries is strongly connected, through paths of positive length. For the
adjacency matrix of a simple graph that directed graph is the graph itself, so on a vertex type
with at least two elements the adjacency matrix is irreducible exactly when the graph is
connected. On one vertex the graph is connected while its adjacency matrix `0` is not
irreducible, since no path of positive length leads from the vertex to itself.

The statement holds over any linearly ordered ring in which `0 < 1`, such as `ℤ`, `ℚ` and `ℝ`.

## Main results

* `SimpleGraph.isIrreducible_adjMatrix_iff`: on at least two vertices, the adjacency matrix is
  irreducible if and only if the graph is connected.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer (2012), Section 3.1, p. 33.
* D. Cvetkovic, P. Rowlinson, S. Simic, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Section 1.3, p. 15.

The statement and a proof through walk counting are in lean-ASGT,
`ASGT/GraphSpectra/SpectralTheory.lean` (`isIrreducible_adjMatrix_iff`, over `ℝ`); the proof here
goes through chains of edges instead.
-/

public section

namespace SimpleGraph

variable {V R : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Irreducibility of the adjacency matrix.** On a vertex type with at least two elements, the
adjacency matrix of a graph over a linearly ordered ring in which `0 < 1` is irreducible if and
only if the graph is connected. -/
theorem isIrreducible_adjMatrix_iff [Nontrivial V] [Ring R] [LinearOrder R] [ZeroLEOneClass R]
    [NeZero (1 : R)] : (G.adjMatrix R).IsIrreducible ↔ G.Connected := by
  simp only [Matrix.isIrreducible_iff_forall_transGen adjMatrix_apply_nonneg,
    adjMatrix_apply_pos_iff, connected_iff_forall_transGen_adj]

end SimpleGraph
