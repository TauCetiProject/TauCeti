/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Hermitian matrices with simple spectrum

A Hermitian matrix `A` has *simple spectrum* when its eigenvalues are pairwise distinct, that is,
when `hA.eigenvalues` is injective. Conjugating by the unitary matrix of an orthonormal eigenbasis
turns `A` into the diagonal matrix of its eigenvalues, and a matrix commuting with a diagonal
matrix of pairwise distinct entries is itself diagonal. So every matrix commuting with `A` is
diagonal in the eigenbasis of `A`: the commutant of `A` is commutative. Over `ℝ` the diagonal
entries are real, so every real matrix commuting with `A` is symmetric.

These are the linear-algebra facts behind the statement that a graph whose adjacency eigenvalues
are all simple has an elementary abelian `2`-group as automorphism group: the permutation matrices
of automorphisms commute with the adjacency matrix, so they commute with each other and are
symmetric, hence involutions.

## Main results

* `Matrix.IsHermitian.injective_eigenvalues_iff`: simplicity of the spectrum does not depend on
  how the eigenvalues are indexed.
* `Matrix.IsHermitian.isDiag_conjStarAlgAut_star_eigenvectorUnitary_of_commute`: a matrix
  commuting with `A` is diagonal in the eigenbasis of `A`.
* `Matrix.IsHermitian.commute_of_injective_eigenvalues`: two matrices commuting with `A`
  commute with each other.
* `Matrix.IsHermitian.isHermitian_of_commute_of_injective_eigenvalues`: over `ℝ`, a matrix
  commuting with `A` is symmetric.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.6,
  Corollary 1.6.1.
-/

public section

open Function Unitary

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B C : Matrix n n 𝕜}

/-- The eigenvalues of a Hermitian matrix are pairwise distinct whether they are indexed by the
index type of the matrix or listed in nonincreasing order. -/
theorem injective_eigenvalues_iff (hA : A.IsHermitian) :
    Injective hA.eigenvalues ↔ Injective hA.eigenvalues₀ :=
  Equiv.injective_comp _ _

/-- If the Hermitian matrix `A` has simple spectrum, every matrix commuting with `A` becomes
diagonal after conjugation by the unitary matrix of the eigenbasis of `A`. -/
theorem isDiag_conjStarAlgAut_star_eigenvectorUnitary_of_commute (hA : A.IsHermitian)
    (h : Injective hA.eigenvalues) (hB : Commute A B) :
    (conjStarAlgAut 𝕜 _ (star hA.eigenvectorUnitary) B).IsDiag := by
  have hB' := hB.map (conjStarAlgAut 𝕜 (Matrix n n 𝕜) (star hA.eigenvectorUnitary))
  rw [hA.conjStarAlgAut_star_eigenvectorUnitary] at hB'
  exact TauCeti.isDiag_of_commute_diagonal (RCLike.ofReal_injective.comp h) hB'

/-- If the Hermitian matrix `A` has simple spectrum, any two matrices commuting with `A` commute
with each other: the commutant of `A` is commutative. -/
theorem commute_of_injective_eigenvalues (hA : A.IsHermitian) (h : Injective hA.eigenvalues)
    (hB : Commute A B) (hC : Commute A C) : Commute B C := by
  set φ := conjStarAlgAut 𝕜 (Matrix n n 𝕜) (star hA.eigenvectorUnitary)
  have hBC : Commute (φ B) (φ C) := by
    rw [← (hA.isDiag_conjStarAlgAut_star_eigenvectorUnitary_of_commute h hB).diagonal_diag,
      ← (hA.isDiag_conjStarAlgAut_star_eigenvectorUnitary_of_commute h hC).diagonal_diag]
    exact commute_diagonal _ _
  simpa only [StarAlgEquiv.symm_apply_apply] using hBC.map φ.symm

/-- If the real symmetric matrix `A` has simple spectrum, every real matrix commuting with `A` is
symmetric. -/
theorem isHermitian_of_commute_of_injective_eigenvalues {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (h : Injective hA.eigenvalues) (hB : Commute A B) : B.IsHermitian := by
  have hd := (hA.isDiag_conjStarAlgAut_star_eigenvectorUnitary_of_commute h hB).diagonal_diag
  have hφ : conjStarAlgAut ℝ (Matrix n n ℝ) (star hA.eigenvectorUnitary) (star B) =
      conjStarAlgAut ℝ (Matrix n n ℝ) (star hA.eigenvectorUnitary) B := by
    rw [map_star, ← hd, star_eq_conjTranspose, diagonal_conjTranspose, star_trivial]
  rw [IsHermitian, ← star_eq_conjTranspose]
  exact (conjStarAlgAut ℝ (Matrix n n ℝ) (star hA.eigenvectorUnitary)).injective hφ

end Matrix.IsHermitian
