/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Algebra.Polynomial.Star
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Polynomials in the adjacency matrix

For a real polynomial `p` and the real adjacency matrix `A` of a finite simple graph, the matrix
`p(A)` is determined by the values of `p` on the adjacency spectrum: its trace is the sum of
`p(θ)` over the spectrum, with multiplicity, and `p(A) = 0` exactly when `p` vanishes at every
adjacency eigenvalue. For a connected `k`-regular graph on `n` vertices the eigenvalue `k` is
simple with the all-ones eigenvector, so a polynomial with `f(k) = n` that vanishes at the other
eigenvalues gives the all-ones matrix `f(A) = J`. This is Hoffman's observation that `J` is a
polynomial in `A`; it is what makes the sum of the predistance polynomials of a regular graph
evaluate to `J`.

## Main results

* `SimpleGraph.trace_aeval_adjMatrix`: `tr p(A) = ∑ p(θ)` over the adjacency spectrum.
* `SimpleGraph.aeval_adjMatrix_eq_zero_iff`: `p(A) = 0` if and only if `p` vanishes on the
  adjacency spectrum.
* `SimpleGraph.IsRegularOfDegree.le_of_mem_adjSpectrum`: in a `k`-regular graph every adjacency
  eigenvalue is at most `k`.
* `SimpleGraph.IsRegularOfDegree.aeval_adjMatrix_eq_of_eval`: in a connected `k`-regular graph
  on `n` vertices, `f(A) = J` when `f(k) = n` and `f` vanishes at the other eigenvalues.

## References

* A. J. Hoffman, *On the polynomial of a graph*, Amer. Math. Monthly 70 (1963), 30–36.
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
  have hp : (aeval (G.adjMatrix ℝ) p)ᴴ = aeval (G.adjMatrix ℝ) p :=
    ((G.isHermitian_adjMatrix ℝ).isSelfAdjoint.aeval p).isHermitian.eq
  rw [← trace_conjTranspose_mul_self_eq_zero_iff, hp, ← map_mul, trace_aeval_adjMatrix,
    adjSpectrum_def, Multiset.map_map, Finset.sum_map_val,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by simpa using mul_self_nonneg _]
  simp

variable {G}

/-- In a `k`-regular graph every adjacency eigenvalue is at most `k`. -/
theorem IsRegularOfDegree.le_of_mem_adjSpectrum {k : ℕ} (hk : G.IsRegularOfDegree k) {θ : ℝ}
    (hθ : θ ∈ G.adjSpectrum) : θ ≤ k := by
  have : Nonempty V := by
    rw [← Fintype.card_pos_iff, ← G.card_adjSpectrum]
    exact Multiset.card_pos_iff_exists_mem.2 ⟨θ, hθ⟩
  exact hk.largestEigenvalue_eq ▸ G.le_largestEigenvalue_of_mem_adjSpectrum hθ

/-- In a connected `k`-regular graph on `n` vertices, a real polynomial `f` with `f(k) = n` that
vanishes at every other adjacency eigenvalue satisfies `f(A) = J`, the all-ones matrix. -/
theorem IsRegularOfDegree.aeval_adjMatrix_eq_of_eval {k : ℕ} (hk : G.IsRegularOfDegree k)
    (hc : G.Connected) {f : ℝ[X]} (hfk : f.eval (k : ℝ) = Fintype.card V)
    (hf : ∀ θ ∈ G.adjSpectrum, θ ≠ k → f.eval θ = 0) :
    aeval (G.adjMatrix ℝ) f = of fun _ _ ↦ 1 := by
  have : Nonempty V := hc.nonempty
  set M := aeval (G.adjMatrix ℝ) f with hM
  -- `(X - k) f` vanishes on the spectrum, so `A M = k M`: every column of `M` is an eigenvector
  -- of `A` for `k`, hence constant on the connected graph `G`
  have hAM : G.adjMatrix ℝ * M = (k : ℝ) • M := by
    have h := (G.aeval_adjMatrix_eq_zero_iff ((X - C (k : ℝ)) * f)).2 fun θ hθ ↦ by
      by_cases hθk : θ = k
      · simp [hθk]
      · simp [hf θ hθ hθk]
    rwa [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, smul_one_mul] at h
  have hcol (j x y : V) : M x j = M y j := by
    have hv : (fun i ↦ M i j) ∈ Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin (k : ℝ) := by
      rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
      ext i
      have h := congrFun (congrFun hAM i) j
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, h]
    rw [hk.eigenspace_adjMatrix_eq_ker_lapMatrix, LinearMap.mem_ker, mulVecLin_apply,
      lapMatrix_mulVec_eq_zero_iff_forall_reachable] at hv
    exact hv x y (hc.preconnected x y)
  have hsymm (x y : V) : M x y = M y x := by
    simpa using (((G.isHermitian_adjMatrix ℝ).isSelfAdjoint.aeval f).isHermitian.apply x y).symm
  -- so `M = c J` with `c = M x₀ x₀`, and comparing traces gives `c = 1`, as `k` is a simple
  -- eigenvalue
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hconst (x y : V) : M x y = M x₀ x₀ := by
    rw [hcol y x x₀, hsymm, hcol x₀ y x₀]
  have hcount : G.adjSpectrum.count (k : ℝ) = 1 := by
    rw [← hk.largestEigenvalue_eq]
    exact hc.perronFrobenius.1
  have htr : M.trace = Fintype.card V := by
    rw [hM, trace_aeval_adjMatrix, Multiset.sum_map_eq_nsmul_single (k : ℝ)
      fun θ hθk hθ ↦ hf θ hθ hθk, hcount, one_smul, hfk]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Matrix.trace, Matrix.diag_apply] at htr
  rw [Finset.sum_congr rfl fun x _ ↦ hconst x x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at htr
  ext x y
  rw [of_apply, hconst, ← mul_div_cancel_left₀ (M x₀ x₀) hn, htr, div_self hn]

end SimpleGraph
