/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Laplacian spectra as multisets

`SimpleGraph.lapSpectrum` and `SimpleGraph.signlessLapSpectrum` collect the real
eigenvalues of the two Laplacians with multiplicity. Their sums are twice the
edge count (`SimpleGraph.sum_lapSpectrum`, `SimpleGraph.sum_signlessLapSpectrum`),
using `SimpleGraph.sum_lapEigenvalues` and `Matrix.IsHermitian.sum_eigenvalues₀_eq_re_trace`.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The multiset of Laplacian eigenvalues of `G`, obtained from `SimpleGraph.lapEigenvalues`. -/
noncomputable def lapSpectrum : Multiset ℝ :=
  univ.val.map G.lapEigenvalues

/-- `G.lapSpectrum` is the multiset of indexed Laplacian eigenvalues. -/
@[simp] theorem lapSpectrum_def : G.lapSpectrum = univ.val.map G.lapEigenvalues := by
  rw [lapSpectrum]

/-- Summing `G.lapSpectrum` is the same as summing its indexed eigenvalues. -/
theorem lapSpectrum_sum : G.lapSpectrum.sum = ∑ i, G.lapEigenvalues i := by
  rw [G.lapSpectrum_def, Finset.sum_map_val]

/-- The multiset of signless Laplacian eigenvalues of `G`, obtained from
`Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def signlessLapSpectrum : Multiset ℝ :=
  univ.val.map (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀

/-- `G.signlessLapSpectrum` is the multiset of indexed signless Laplacian eigenvalues. -/
@[simp] theorem signlessLapSpectrum_def :
    G.signlessLapSpectrum = univ.val.map (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ := by
  rw [signlessLapSpectrum]

/-- Summing `G.signlessLapSpectrum` is the same as summing its indexed eigenvalues. -/
theorem signlessLapSpectrum_sum :
    G.signlessLapSpectrum.sum = ∑ i, (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ i := by
  rw [G.signlessLapSpectrum_def, Finset.sum_map_val]

/-- The sum of `G.lapSpectrum` is twice the number of edges of `G`.
See Brouwer and Haemers, *Spectra of Graphs*, §1.3. -/
theorem sum_lapSpectrum : G.lapSpectrum.sum = 2 * (G.edgeFinset.card : ℝ) :=
  G.lapSpectrum_sum.trans G.sum_lapEigenvalues

/-- The sum of `G.signlessLapSpectrum` is twice the number of edges of `G`.
See Brouwer and Haemers, *Spectra of Graphs*, §1.3. -/
theorem sum_signlessLapSpectrum : G.signlessLapSpectrum.sum = 2 * (G.edgeFinset.card : ℝ) := by
  have hsum : G.signlessLapSpectrum.sum = (G.signlessLapMatrix ℝ).trace := by
    rw [G.signlessLapSpectrum_sum,
      (G.isHermitian_signlessLapMatrix ℝ).sum_eigenvalues₀_eq_re_trace, RCLike.re_to_real]
  rw [hsum, G.trace_signlessLapMatrix_eq_trace_lapMatrix ℝ,
    G.trace_lapMatrix_eq_twice_card_edges (R := ℝ)]

end SimpleGraph
