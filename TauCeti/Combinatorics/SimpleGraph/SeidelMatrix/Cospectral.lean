/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.LinearAlgebra.Matrix.Trace.RankOne
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Seidel-cospectral regular graphs

Two regular graphs of the same degree with equal Seidel characteristic polynomials have
equal adjacency spectra. The vertex types may differ, and may be empty. Equality of the
Seidel characteristic polynomials first determines their common order.

For a regular graph, subtracting the all-ones matrix from the Seidel matrix changes just
one contribution to every trace of a power. Newton's identities therefore recover the
characteristic polynomial of `-I - 2A`, and hence that of the adjacency matrix `A`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §1.8.2, p. 15.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Regular graphs of the same degree with equal Seidel characteristic polynomials have
equal adjacency characteristic polynomials, even on different vertex types. -/
theorem charpoly_adjMatrix_eq_of_charpoly_seidelMatrix_eq {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k)
    (h : (G.seidelMatrix ℝ).charpoly = (H.seidelMatrix ℝ).charpoly) :
    (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
  have hcard : Fintype.card V = Fintype.card W := by
    simpa only [charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h
  let c : ℝ := Fintype.card V - 1 - 2 * k
  have hGu : G.seidelMatrix ℝ *ᵥ (1 : V → ℝ) = c • (1 : V → ℝ) := by
    ext i
    simpa [c] using congrFun (hG.seidelMatrix_mulVec_const ℝ 1) i
  have hHu : H.seidelMatrix ℝ *ᵥ (1 : W → ℝ) = c • (1 : W → ℝ) := by
    ext i
    simpa [c, hcard] using congrFun (hH.seidelMatrix_mulVec_const ℝ 1) i
  have hsub : (G.seidelMatrix ℝ - of 1).charpoly =
      (H.seidelMatrix ℝ - of 1).charpoly := by
    apply Matrix.charpoly_eq_of_trace_pow_eq hcard
    intro j _ _
    have hGtr := trace_pow_add_vecMulVec_of_mulVec_eq_smul hGu (-1) j
    have hHtr := trace_pow_add_vecMulVec_of_mulVec_eq_smul hHu (-1) j
    have hJG : vecMulVec (1 : V → ℝ) (-1) = -(of 1 : Matrix V V ℝ) := by
      ext i j
      simp [vecMulVec_apply]
    have hJH : vecMulVec (1 : W → ℝ) (-1) = -(of 1 : Matrix W W ℝ) := by
      ext i j
      simp [vecMulVec_apply]
    rw [hJG, ← sub_eq_add_neg] at hGtr
    rw [hJH, ← sub_eq_add_neg] at hHtr
    rw [hGtr, hHtr, Matrix.trace_pow_eq_of_charpoly_eq h j]
    simp [dotProduct, hcard]
  have hsubshift := congrArg (fun p : ℝ[X] ↦ p.comp (X + C (-1))) hsub
  rw [← charpoly_sub_scalar, ← charpoly_sub_scalar] at hsubshift
  have hscaled : ((-2 : ℝ) • G.adjMatrix ℝ).charpoly =
      ((-2 : ℝ) • H.adjMatrix ℝ).charpoly := by
    convert hsubshift using 2 <;>
      rw [seidelMatrix_eq_of_one_sub_one_sub_two_nsmul_adjMatrix ℝ, scalar_apply,
        ← smul_one_eq_diagonal] <;> module
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (C (-2) * X)) hscaled
  rw [charpoly_smul_comp_C_mul_X, charpoly_smul_comp_C_mul_X, ← hcard] at hcomp
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hcomp

/-- Regular graphs of the same degree with equal Seidel characteristic polynomials are
adjacency-cospectral (Brouwer–Haemers, §1.8.2). -/
theorem adjSpectrum_eq_of_charpoly_seidelMatrix_eq {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k)
    (h : (G.seidelMatrix ℝ).charpoly = (H.seidelMatrix ℝ).charpoly) :
    G.adjSpectrum = H.adjSpectrum := by
  rw [G.adjSpectrum_eq_roots_charpoly, H.adjSpectrum_eq_roots_charpoly,
    charpoly_adjMatrix_eq_of_charpoly_seidelMatrix_eq hG hH h]

end SimpleGraph
