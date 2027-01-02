/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Seidel-cospectral regular graphs

Two regular graphs of the same degree with equal Seidel characteristic polynomials have
equal adjacency spectra. The vertex types may differ, and may be empty. Equality of the
Seidel characteristic polynomials first determines their common order.

For a regular graph, subtracting the all-ones matrix from the Seidel matrix changes just
one factor of its characteristic polynomial. The rank-one perturbation identity recovers
the characteristic polynomial of `-I - 2A`, and hence that of the adjacency matrix `A`
whenever multiplication by `2` is injective in the coefficient ring.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §1.8.2, p. 15.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Subtracting the all-ones matrix from a regular graph's Seidel matrix replaces its
constant-eigenvector factor in the characteristic polynomial, in cross-multiplied form. -/
theorem IsRegularOfDegree.charpoly_seidelMatrix_sub_of_one {k : ℕ}
    (hG : G.IsRegularOfDegree k) (R : Type*) [CommRing R] :
    (X - C ((Fintype.card V : R) - 1 - 2 * k)) *
        (G.seidelMatrix R - of 1).charpoly =
      (X - C (-1 - 2 * (k : R))) * (G.seidelMatrix R).charpoly := by
  have hu : G.seidelMatrix R *ᵥ (1 : V → R) =
      ((Fintype.card V : R) - 1 - 2 * k) • (1 : V → R) := by
    ext i
    simpa using congrFun (hG.seidelMatrix_mulVec_const R 1) i
  have hJ : vecMulVec (1 : V → R) (-1) = -(of 1 : Matrix V V R) := by
    ext i j
    simp [vecMulVec_apply]
  have hd : (-1 : V → R) ⬝ᵥ 1 = -(Fintype.card V : R) := by
    simp [dotProduct_one]
  have hc : (Fintype.card V : R) - 1 - 2 * k + -(Fintype.card V : R) =
      -1 - 2 * k := by ring
  have hcp := charpoly_add_vecMulVec_of_mulVec_eq_smul hu (-1)
  simpa only [hJ, ← sub_eq_add_neg, hd, hc] using hcp

/-- Regular graphs of the same degree with equal Seidel characteristic polynomials have
equal adjacency characteristic polynomials over any commutative ring in which `2` is regular,
even on different vertex types. -/
theorem charpoly_adjMatrix_eq_of_charpoly_seidelMatrix_eq
    {R : Type*} [CommRing R] (h2 : IsRegular (2 : R)) {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k)
    (h : (G.seidelMatrix R).charpoly = (H.seidelMatrix R).charpoly) :
    (G.adjMatrix R).charpoly = (H.adjMatrix R).charpoly := by
  nontriviality R
  have hcard : Fintype.card V = Fintype.card W := by
    simpa only [charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h
  have hsub : (G.seidelMatrix R - of 1).charpoly =
      (H.seidelMatrix R - of 1).charpoly := by
    apply (monic_X_sub_C ((Fintype.card V : R) - 1 - 2 * k)).isRegular.left
    dsimp only
    rw [hG.charpoly_seidelMatrix_sub_of_one R, hcard,
      hH.charpoly_seidelMatrix_sub_of_one R, h]
  have hsubshift := congrArg (fun p : R[X] ↦ p.comp (X + C (-1))) hsub
  rw [← charpoly_sub_scalar, ← charpoly_sub_scalar] at hsubshift
  have hscaled : ((-2 : R) • G.adjMatrix R).charpoly =
      ((-2 : R) • H.adjMatrix R).charpoly := by
    convert hsubshift using 2 <;>
      rw [seidelMatrix_eq_of_one_sub_one_sub_two_nsmul_adjMatrix R, scalar_apply,
        ← smul_one_eq_diagonal] <;> module
  have hcomp := congrArg (fun p : R[X] ↦ p.comp (C (-2) * X)) hscaled
  rw [charpoly_smul_comp_C_mul_X, charpoly_smul_comp_C_mul_X, ← hcard] at hcomp
  ext i
  have hi := congrArg (fun p : R[X] ↦ p.coeff i) hcomp
  simp only [coeff_C_mul] at hi
  have hneg : IsRegular (-2 : R) := by
    simpa using isUnit_neg_one.isRegular.mul h2
  exact (hneg.pow _).left hi

/-- Regular graphs of the same degree with equal Seidel characteristic polynomials are
adjacency-cospectral (Brouwer–Haemers, §1.8.2). -/
theorem adjSpectrum_eq_of_charpoly_seidelMatrix_eq {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k)
    (h : (G.seidelMatrix ℝ).charpoly = (H.seidelMatrix ℝ).charpoly) :
    G.adjSpectrum = H.adjSpectrum := by
  rw [G.adjSpectrum_eq_roots_charpoly, H.adjSpectrum_eq_roots_charpoly,
    charpoly_adjMatrix_eq_of_charpoly_seidelMatrix_eq
      (isRegular_iff_ne_zero.mpr (by norm_num)) hG hH h]

end SimpleGraph
