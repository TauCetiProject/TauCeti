/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# The signless Laplacian spectrum

## Main definitions

* `SimpleGraph.signlessLapSpectrum`: the real signless Laplacian eigenvalues with multiplicity.

## Main results

* `SimpleGraph.signlessLapSpectrum_card`: the multiset has one entry per vertex.
* `SimpleGraph.mem_signlessLapSpectrum_iff`: its support is the real matrix spectrum.
* `SimpleGraph.sum_signlessLapSpectrum`: its sum is twice the number of edges.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.3.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The eigenvalues of the real signless Laplacian of `G`, counted with multiplicity. -/
noncomputable def signlessLapSpectrum : Multiset ℝ :=
  (G.signlessLapMatrix ℝ).charpoly.roots

/-- The signless Laplacian spectrum consists of the roots of its characteristic polynomial. -/
theorem signlessLapSpectrum_eq_roots_charpoly :
    G.signlessLapSpectrum = (G.signlessLapMatrix ℝ).charpoly.roots := (rfl)

/-- The signless Laplacian spectrum has one entry for each vertex, counting multiplicity. -/
@[simp] theorem signlessLapSpectrum_card : G.signlessLapSpectrum.card = Fintype.card V := by
  rw [G.signlessLapSpectrum_eq_roots_charpoly,
    ← (G.isHermitian_signlessLapMatrix ℝ).splits_charpoly.natDegree_eq_card_roots,
    charpoly_natDegree_eq_dim]

/-- Membership in the signless Laplacian eigenvalue multiset is membership in the real matrix
spectrum. -/
@[simp] theorem mem_signlessLapSpectrum_iff {μ : ℝ} :
    μ ∈ G.signlessLapSpectrum ↔ μ ∈ spectrum ℝ (G.signlessLapMatrix ℝ) := by
  rw [G.signlessLapSpectrum_eq_roots_charpoly, Polynomial.mem_roots (charpoly_monic _).ne_zero,
    mem_spectrum_iff_isRoot_charpoly]

/-- The signless Laplacian eigenvalues sum to twice the number of edges of `G`. -/
@[simp] theorem sum_signlessLapSpectrum :
    G.signlessLapSpectrum.sum = 2 * (G.edgeFinset.card : ℝ) := by
  rw [G.signlessLapSpectrum_eq_roots_charpoly,
    ← trace_eq_sum_roots_charpoly_of_splits (G.isHermitian_signlessLapMatrix ℝ).splits_charpoly,
    G.trace_signlessLapMatrix_eq_trace_lapMatrix ℝ,
    G.trace_lapMatrix_eq_twice_card_edges (R := ℝ)]

end SimpleGraph
