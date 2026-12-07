/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration

/-!
# Analytic properties of eigenvalue enumerations

An eigenvalue enumeration lists the roots of a matrix's characteristic polynomial with algebraic
multiplicity, as defined in `TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration`. Over a normed
field, the spectral radius is the largest modulus of its values. The real eigenvalues of a
Hermitian matrix, read in the scalar field, form an enumeration.

See L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 24.

## Main results

* `Matrix.IsEigenvalueEnumeration.spectralRadius_eq_iSup`: the spectral radius is the largest
  modulus of the values of an enumeration, and is zero for a matrix with no rows.
* `Matrix.IsHermitian.isEigenvalueEnumeration_eigenvalues`,
  `Matrix.IsHermitian.isEigenvalueEnumeration_eigenvalues₀`: the eigenvalues of a Hermitian
  matrix enumerate its spectrum.
-/

public section

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n]

/-- Over a normed field, the spectral radius of `A` is the largest norm of the values of an
enumeration of its eigenvalues; it is `0` for a matrix with no rows. -/
theorem IsEigenvalueEnumeration.spectralRadius_eq_iSup [NormedField K] {A : Matrix n n K}
    {α : n → K} (h : A.IsEigenvalueEnumeration α) :
    spectralRadius K A = ⨆ i, ‖α i‖ₑ := by
  rw [spectralRadius_eq_of_unital, ← h.range_eq_spectrum, iSup_range]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The real eigenvalues of a Hermitian matrix, read in the scalar field, enumerate its
eigenvalues. -/
theorem IsHermitian.isEigenvalueEnumeration_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.IsEigenvalueEnumeration fun i ↦ (hA.eigenvalues i : 𝕜) := by
  rw [isEigenvalueEnumeration_iff_map_univ, hA.roots_charpoly_eq_eigenvalues, Function.comp_def]

/-- The eigenvalues of a Hermitian matrix indexed by `Fin k`, in decreasing order and read in
the scalar field, enumerate its eigenvalues. -/
theorem IsHermitian.isEigenvalueEnumeration_eigenvalues₀ {k : ℕ} {A : Matrix (Fin k) (Fin k) 𝕜}
    (hA : A.IsHermitian) :
    A.IsEigenvalueEnumeration
      fun i ↦ (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) : 𝕜) := by
  rw [isEigenvalueEnumeration_iff_map_univ, hA.roots_charpoly_eq_eigenvalues₀]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (finCongr (Fintype.card_fin k).symm),
    Multiset.map_map]
  simp only [Function.comp_def, finCongr_apply]

end RCLike

end Matrix
