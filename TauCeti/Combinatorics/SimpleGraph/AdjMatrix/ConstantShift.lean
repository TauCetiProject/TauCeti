/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Eigenvalues.Order
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Adjacency spectra of graphs close to a constant matrix

Let `A` be the adjacency matrix of a finite simple graph on `n` vertices and let `c` be a real
number. The matrix with every entry equal to `c ≥ 0` has the eigenvalue `c * n` once and the
eigenvalue `0` otherwise, so Weyl's perturbation bound compares the adjacency spectrum with these
values: up to the Euclidean operator norm of the matrix with entries `A i j - c`, the largest
eigenvalue is `c * n` and all other eigenvalues vanish. This separates the one large eigenvalue
of a graph of edge density about `c` from the rest of its spectrum.

## Main results

* `SimpleGraph.abs_largestEigenvalue_sub_mul_card_le_l2_opNorm`: for `c ≥ 0`, the largest
  adjacency eigenvalue differs from `c * n` by at most the norm of the difference.
* `SimpleGraph.nontrivialSpectralRadius_le_l2_opNorm_sub_const`: for every real `c`, the
  nontrivial spectral radius is at most the norm of the difference.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace SimpleGraph

/-- A matrix with all entries equal to a nonnegative constant is positive semidefinite. -/
private theorem posSemidef_const {V : Type*} {c : ℝ} (hc : 0 ≤ c) :
    (of fun _ _ ↦ c : Matrix V V ℝ).PosSemidef :=
  TauCeti.posSemidef_const_of_nonneg hc

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- After the first one, the sorted eigenvalues of a nonnegative constant matrix vanish. -/
private theorem eigenvalues₀_const_of_ne_zero {c : ℝ} (hc : 0 ≤ c) {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) ≠ 0) : (posSemidef_const (V := V) hc).isHermitian.eigenvalues₀ i = 0 := by
  refine (posSemidef_const hc).eigenvalues₀_eq_zero_of_rank_le (d := 1) ?_ i
    (Nat.one_le_iff_ne_zero.2 hi)
  have h : (of fun _ _ ↦ c : Matrix V V ℝ) = vecMulVec (fun _ ↦ c) fun _ ↦ 1 := by
    ext i j
    simp [vecMulVec_apply]
  exact h ▸ rank_vecMulVec_le _ _

/-- The largest eigenvalue of a nonnegative constant matrix is its trace. -/
private theorem eigenvalues₀_const_zero [Nonempty V] {c : ℝ} (hc : 0 ≤ c) :
    (posSemidef_const (V := V) hc).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      c * Fintype.card V := by
  have h := (posSemidef_const (V := V) hc).isHermitian.sum_eigenvalues₀_eq_re_trace
  rw [Finset.sum_eq_single_of_mem ⟨0, Fintype.card_pos⟩ (Finset.mem_univ _) fun i _ hi ↦
    eigenvalues₀_const_of_ne_zero hc fun h0 ↦ hi (Fin.ext h0)] at h
  simpa [trace, mul_comm] using h

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The largest adjacency eigenvalue of a graph on `n` vertices differs from `c * n`, for `c ≥ 0`,
by at most the Euclidean operator norm of the matrix with entries `A i j - c`. -/
theorem abs_largestEigenvalue_sub_mul_card_le_l2_opNorm [Nonempty V] {c : ℝ} (hc : 0 ≤ c) :
    |G.largestEigenvalue - c * Fintype.card V| ≤ ‖G.adjMatrix ℝ - of fun _ _ ↦ c‖ := by
  rw [G.largestEigenvalue_def, G.adjEigenvalues_def, ← eigenvalues₀_const_zero hc]
  exact (G.isHermitian_adjMatrix ℝ).abs_eigenvalues₀_sub_le_norm _ _

/-- The nontrivial spectral radius of a graph is at most the Euclidean operator norm of the
matrix with entries `A i j - c`, for every real `c`. -/
theorem nontrivialSpectralRadius_le_l2_opNorm_sub_const (c : ℝ) :
    G.nontrivialSpectralRadius ≤ ‖G.adjMatrix ℝ - of fun _ _ ↦ c‖ := by
  refine (G.nontrivialSpectralRadius_le_iff (norm_nonneg _)).2 fun i hi ↦ ?_
  rcases le_total 0 c with hc | hc
  · have h := (G.isHermitian_adjMatrix ℝ).abs_eigenvalues₀_sub_le_norm
      (posSemidef_const hc).isHermitian i
    rwa [eigenvalues₀_const_of_ne_zero hc hi, sub_zero, ← G.adjEigenvalues_def] at h
  -- For `c ≤ 0` the shift is positive semidefinite, so it can only raise the largest eigenvalue.
  have : Nonempty V := Fintype.card_pos_iff.1 i.pos
  have hshift : G.adjMatrix ℝ ≤ G.adjMatrix ℝ - of fun _ _ ↦ c := by
    rw [Matrix.le_iff]
    convert posSemidef_const (V := V) (neg_nonneg.2 hc) using 1
    ext i j
    simp
  have hB := (G.isHermitian_adjMatrix ℝ).sub
    (IsHermitian.ext fun _ _ ↦ by simp : (of fun _ _ ↦ c : Matrix V V ℝ).IsHermitian)
  calc |G.adjEigenvalues i| ≤ G.largestEigenvalue := G.abs_adjEigenvalues_le i
    _ ≤ hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [G.largestEigenvalue_def, G.adjEigenvalues_def]
      exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀_le_eigenvalues₀_of_le hshift _
    _ ≤ ‖G.adjMatrix ℝ - of fun _ _ ↦ c‖ :=
      (le_abs_self _).trans (hB.norm_eigenvalues₀_le_l2_opNorm _)

end SimpleGraph
