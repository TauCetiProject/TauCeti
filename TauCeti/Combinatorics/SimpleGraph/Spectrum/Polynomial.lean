/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Algebra.Polynomial.Star
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
  -- continuous functional calculus: `p(A) = 0` iff `p` vanishes on `spectrum ℝ A`
  have hA : IsSelfAdjoint (G.adjMatrix ℝ) := G.isHermitian_adjMatrix ℝ
  rw [← cfc_polynomial (ha := hA) p (G.adjMatrix ℝ),
    ← cfc_zero (ha := hA) ℝ (G.adjMatrix ℝ),
    cfc_eq_cfc_iff_eqOn]
  simp only [Set.EqOn, Pi.zero_apply, mem_adjSpectrum_iff]

variable {G}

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
    simpa [sub_mul, sub_eq_zero, hM, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul] using h
  have hcol (j x y : V) : M x j = M y j := by
    refine hk.eq_of_mem_eigenspace_adjMatrix hc (v := fun i ↦ M i j) ?_ x y
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
    ext i
    simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hAM i) j
  have hsymm (x y : V) : M x y = M y x := by
    simpa using (((G.isHermitian_adjMatrix ℝ).isSelfAdjoint.aeval f).isHermitian.apply x y).symm
  -- so `M = c J` with `c = M x₀ x₀`, and comparing traces gives `c = 1`, as `k` is a simple
  -- eigenvalue
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hconst (x y : V) : M x y = M x₀ x₀ := by
    rw [hcol y x x₀, hsymm, hcol x₀ y x₀]
  have htr : M.trace = Fintype.card V := by
    rw [hM, trace_aeval_adjMatrix, hk.sum_map_adjSpectrum_eq_of_eq_zero hc hf, hfk]
  set c := M x₀ x₀
  have hMc : M = c • of fun _ _ ↦ (1 : ℝ) := by
    ext x y
    simp [hconst x y]
  -- `n c = tr M = n`, so `c = 1`
  have hc1 : c = 1 := by
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine mul_left_cancel₀ hn ?_
    simpa [hMc, Matrix.trace] using htr
  rw [hMc, hc1, one_smul]

end SimpleGraph
