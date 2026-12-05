/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.RingTheory.Polynomial.RootEnumeration
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenvalue enumerations of square matrices

A family `α : n → R` indexed by the rows of a square matrix `A` over an integral domain `R`
*enumerates the eigenvalues* of `A` when it lists the roots of the characteristic polynomial of
`A` with algebraic multiplicity, so that the multiset of its values is `A.charpoly.roots`. This is
the root enumeration `Polynomial.IsRootEnumeration` of `A.charpoly` in `R` itself.

Such an enumeration exists exactly when the characteristic polynomial splits, in particular over
an algebraically closed field. Its product is the determinant and its sum is the trace; over a
field its values are the spectrum, and over a normed field the spectral radius is the largest
modulus of its values. The real eigenvalues of a Hermitian matrix, read in the scalar field,
form an enumeration. See L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997,
Lecture 24.

## Main definitions

* `Matrix.IsEigenvalueEnumeration A α`: `α` lists the eigenvalues of `A` with algebraic
  multiplicity.

## Main results

* `Matrix.isEigenvalueEnumeration_iff_map_univ`, `Matrix.isEigenvalueEnumeration_iff_ofFn`: the
  multiset of values of `α` is the multiset of roots of the characteristic polynomial.
* `Matrix.exists_isEigenvalueEnumeration_iff_splits`: an enumeration exists if and only if the
  characteristic polynomial splits; `Matrix.exists_isEigenvalueEnumeration` over an
  algebraically closed field.
* `Matrix.IsEigenvalueEnumeration.range_eq_spectrum`: over a field, the values of an enumeration
  form the spectrum.
* `Matrix.IsEigenvalueEnumeration.prod_eq_det_and_sum_eq_trace`: the product of an enumeration is
  the determinant and its sum is the trace.
* `Matrix.IsEigenvalueEnumeration.spectralRadius_eq_iSup`: the spectral radius is the largest
  modulus of the values of an enumeration.
* `Matrix.isEigenvalueEnumeration_eigenvalues`, `Matrix.isEigenvalueEnumeration_eigenvalues₀`:
  the eigenvalues of a Hermitian matrix enumerate its spectrum.
-/

public section

open Polynomial

namespace Matrix

variable {n m R K : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section CommRing

variable [CommRing R] [IsDomain R]

/-- `α` **enumerates the eigenvalues** of the square matrix `A`: it lists the roots of the
characteristic polynomial of `A` in `R` with algebraic multiplicity, that is, `α` is a root
enumeration of `A.charpoly` in `R`. -/
def IsEigenvalueEnumeration (A : Matrix n n R) (α : n → R) : Prop :=
  A.charpoly.IsRootEnumeration α

/-- An eigenvalue enumeration is a root enumeration of the characteristic polynomial. -/
theorem isEigenvalueEnumeration_iff_isRootEnumeration {A : Matrix n n R} {α : n → R} :
    A.IsEigenvalueEnumeration α ↔ A.charpoly.IsRootEnumeration α :=
  Iff.rfl

/-- `α` enumerates the eigenvalues of `A` if and only if the multiset of its values is the
multiset of roots of the characteristic polynomial of `A`. -/
theorem isEigenvalueEnumeration_iff_map_univ (A : Matrix n n R) (α : n → R) :
    A.IsEigenvalueEnumeration α ↔ Multiset.map α Finset.univ.val = A.charpoly.roots := by
  rw [isEigenvalueEnumeration_iff_isRootEnumeration, isRootEnumeration_iff,
    Algebra.algebraMap_self, Polynomial.map_id, eq_comm]

/-- For a matrix indexed by `Fin k`, `α` enumerates the eigenvalues of `A` if and only if the
multiset of the list `α 0, …, α (k - 1)` is the multiset of roots of the characteristic
polynomial of `A`. -/
theorem isEigenvalueEnumeration_iff_ofFn {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (α : Fin k → R) :
    A.IsEigenvalueEnumeration α ↔ (List.ofFn α : Multiset R) = A.charpoly.roots := by
  rw [isEigenvalueEnumeration_iff_map_univ, Fin.univ_val_map]

/-- Every family enumerates the eigenvalues of a matrix with no rows. -/
@[simp]
theorem isEigenvalueEnumeration_of_isEmpty [IsEmpty n] (A : Matrix n n R) (α : n → R) :
    A.IsEigenvalueEnumeration α := by
  simp [isEigenvalueEnumeration_iff_map_univ, charpoly_isEmpty]

/-- Permuting an enumeration of the eigenvalues gives an enumeration. -/
@[simp]
theorem isEigenvalueEnumeration_comp_perm_iff {A : Matrix n n R} {α : n → R}
    (σ : Equiv.Perm n) :
    A.IsEigenvalueEnumeration (α ∘ σ) ↔ A.IsEigenvalueEnumeration α :=
  isRootEnumeration_comp_equiv_iff σ

/-- Relabelling the rows and columns of a matrix along `e` relabels its eigenvalue
enumerations. -/
theorem isEigenvalueEnumeration_reindex_iff (e : n ≃ m) {A : Matrix n n R} {α : m → R} :
    (A.reindex e e).IsEigenvalueEnumeration α ↔ A.IsEigenvalueEnumeration (α ∘ e) := by
  rw [isEigenvalueEnumeration_iff_isRootEnumeration, charpoly_reindex,
    isEigenvalueEnumeration_iff_isRootEnumeration, isRootEnumeration_comp_equiv_iff]

/-- If `α` enumerates the eigenvalues of `A`, then the characteristic polynomial of `A`
splits. -/
theorem IsEigenvalueEnumeration.splits {A : Matrix n n R} {α : n → R}
    (h : A.IsEigenvalueEnumeration α) : A.charpoly.Splits := by
  rw [splits_iff_card_roots, ← (isEigenvalueEnumeration_iff_map_univ A α).1 h,
    charpoly_natDegree_eq_dim]
  simp

/-- A square matrix has an enumeration of its eigenvalues if and only if its characteristic
polynomial splits. -/
theorem exists_isEigenvalueEnumeration_iff_splits (A : Matrix n n R) :
    (∃ α, A.IsEigenvalueEnumeration α) ↔ A.charpoly.Splits := by
  have h := exists_isRootEnumeration_iff_splits (L := R) (ι := n) (f := A.charpoly)
    (by rw [Algebra.algebraMap_self, Polynomial.map_id, charpoly_natDegree_eq_dim])
  rwa [Algebra.algebraMap_self, Polynomial.map_id] at h

/-- The product of an enumeration of the eigenvalues of `A` is the determinant of `A`. -/
theorem IsEigenvalueEnumeration.prod_eq_det {A : Matrix n n R} {α : n → R}
    (h : A.IsEigenvalueEnumeration α) : ∏ i, α i = A.det := by
  rw [det_eq_prod_roots_charpoly_of_splits h.splits,
    ← (isEigenvalueEnumeration_iff_map_univ A α).1 h, Finset.prod_eq_multiset_prod]

/-- The sum of an enumeration of the eigenvalues of `A` is the trace of `A`. -/
theorem IsEigenvalueEnumeration.sum_eq_trace {A : Matrix n n R} {α : n → R}
    (h : A.IsEigenvalueEnumeration α) : ∑ i, α i = A.trace := by
  rw [trace_eq_sum_roots_charpoly_of_splits h.splits,
    ← (isEigenvalueEnumeration_iff_map_univ A α).1 h, Finset.sum_eq_multiset_sum]

/-- The product and the sum of an enumeration of the eigenvalues of `A` are the determinant and
the trace of `A`. -/
theorem IsEigenvalueEnumeration.prod_eq_det_and_sum_eq_trace {A : Matrix n n R} {α : n → R}
    (h : A.IsEigenvalueEnumeration α) : ∏ i, α i = A.det ∧ ∑ i, α i = A.trace :=
  ⟨h.prod_eq_det, h.sum_eq_trace⟩

end CommRing

section Field

variable [Field K]

/-- Every square matrix over an algebraically closed field has an enumeration of its
eigenvalues. -/
theorem exists_isEigenvalueEnumeration [IsAlgClosed K] (A : Matrix n n K) :
    ∃ α, A.IsEigenvalueEnumeration α :=
  (exists_isEigenvalueEnumeration_iff_splits A).2 (IsAlgClosed.splits _)

/-- Over a field, the values of an enumeration of the eigenvalues of `A` form the spectrum
of `A`. -/
theorem IsEigenvalueEnumeration.range_eq_spectrum {A : Matrix n n K} {α : n → K}
    (h : A.IsEigenvalueEnumeration α) : Set.range α = spectrum K A := by
  ext z
  rw [mem_spectrum_iff_isRoot_charpoly, ← mem_roots A.charpoly_monic.ne_zero,
    ← (isEigenvalueEnumeration_iff_map_univ A α).1 h]
  simp

end Field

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
theorem isEigenvalueEnumeration_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.IsEigenvalueEnumeration fun i ↦ (hA.eigenvalues i : 𝕜) := by
  rw [isEigenvalueEnumeration_iff_map_univ, hA.roots_charpoly_eq_eigenvalues]
  rfl

/-- The eigenvalues of a Hermitian matrix indexed by `Fin k`, in decreasing order and read in
the scalar field, enumerate its eigenvalues. -/
theorem isEigenvalueEnumeration_eigenvalues₀ {k : ℕ} {A : Matrix (Fin k) (Fin k) 𝕜}
    (hA : A.IsHermitian) :
    A.IsEigenvalueEnumeration
      fun i ↦ (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) : 𝕜) := by
  rw [isEigenvalueEnumeration_iff_map_univ, hA.roots_charpoly_eq_eigenvalues₀]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (finCongr (Fintype.card_fin k).symm),
    Multiset.map_map]
  rfl

end RCLike

end Matrix
