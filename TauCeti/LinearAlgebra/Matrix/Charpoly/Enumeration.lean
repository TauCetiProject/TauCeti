/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Eigenvalue enumerations of square matrices

A family `α : n → R` indexed by the rows of a square matrix `A` over an integral domain `R`
*enumerates the eigenvalues* of `A` when it lists the roots of the characteristic polynomial of
`A` with algebraic multiplicity, so that the multiset of its values is `A.charpoly.roots`. This is
the root enumeration `Polynomial.IsRootEnumeration` of `A.charpoly` in `R` itself.

Such an enumeration exists exactly when the characteristic polynomial splits, in particular over
an algebraically closed field. Its product is the determinant and its sum is the trace; over a
field its values are the spectrum. See L. N. Trefethen and D. Bau,
*Numerical Linear Algebra*, SIAM, 1997, Lecture 24.

## Main definitions

* `Matrix.IsEigenvalueEnumeration A α`: `α` lists the eigenvalues of `A` with algebraic
  multiplicity.

## Main results

* `Matrix.isEigenvalueEnumeration_iff_map_univ`, `Matrix.isEigenvalueEnumeration_iff_ofFn`: the
  multiset of values of `α` is the multiset of roots of the characteristic polynomial.
* `Matrix.exists_isEigenvalueEnumeration_iff_splits`: an enumeration exists if and only if the
  characteristic polynomial splits; `Matrix.exists_isEigenvalueEnumeration` over an
  algebraically closed field.
* `Matrix.exists_map_eq_and_isEigenvalueEnumeration`: over any commutative ring, a matrix is the
  image of one whose coefficient ring embeds in an algebraically closed field, where its eigenvalues
  have an enumeration.
* `Matrix.IsEigenvalueEnumeration.range_eq_spectrum`: over a field, the values of an enumeration
  form the spectrum.
* `Matrix.IsEigenvalueEnumeration.prod_eq_det`, `Matrix.IsEigenvalueEnumeration.sum_eq_trace`:
  the product of an enumeration is the determinant and its sum is the trace.
* `Matrix.isEigenvalueEnumeration_iff_charpoly_eq_prod`: an enumeration gives a complete linear
  factorization of the characteristic polynomial.
* `Matrix.IsEigenvalueEnumeration.eval_charpoly`: every entry is a characteristic root.
* `Matrix.isEigenvalueEnumeration_diagonal`,
  `Matrix.IsUpperTriangular.isEigenvalueEnumeration_diag`,
  `Matrix.IsLowerTriangular.isEigenvalueEnumeration_diag`: diagonal entries enumerate the
  eigenvalues of diagonal and triangular matrices.
* `Matrix.isEigenvalueEnumeration_map_iff`: enumerations and injective ring homomorphisms.
* `Matrix.IsEigenvalueEnumeration.smul`: scaling a matrix scales its eigenvalue enumerations.
* `Matrix.isEigenvalueEnumeration_cons_zero_iff`: the eigenvalues are `b, 0, …, 0` exactly when
  the characteristic polynomial is `(X - b) X ^ k`.
* `Matrix.isEigenvalueEnumeration_vecMulVec`: the rank-one matrix `u vᵀ` has the eigenvalues
  `u ⬝ᵥ v, 0, …, 0`.

Analytic properties of these enumerations are developed in
`TauCeti.Analysis.Matrix.Eigenvalues.Enumeration`.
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

/-- Relabelling the rows and columns of a matrix along `e` relabels its eigenvalue
enumerations. -/
@[simp↓] -- Apply before simp expands reindex to submatrix.
theorem isEigenvalueEnumeration_reindex_iff (e : n ≃ m) {A : Matrix n n R} {α : m → R} :
    (A.reindex e e).IsEigenvalueEnumeration α ↔ A.IsEigenvalueEnumeration (α ∘ e) := by
  rw [isEigenvalueEnumeration_iff_isRootEnumeration, charpoly_reindex,
    isEigenvalueEnumeration_iff_isRootEnumeration, isRootEnumeration_comp_equiv_iff]

/-- Permuting an eigenvalue enumeration preserves its multiplicities. -/
@[simp]
theorem isEigenvalueEnumeration_comp_equiv_iff (e : Equiv.Perm n) {A : Matrix n n R}
    {α : n → R} :
    A.IsEigenvalueEnumeration (α ∘ e) ↔ A.IsEigenvalueEnumeration α := by
  rw [isEigenvalueEnumeration_iff_isRootEnumeration,
    isEigenvalueEnumeration_iff_isRootEnumeration, isRootEnumeration_comp_equiv_iff]

/-- An eigenvalue enumeration is equivalent to the corresponding linear factorization of the
characteristic polynomial. -/
theorem isEigenvalueEnumeration_iff_charpoly_eq_prod {A : Matrix n n R} {α : n → R} :
    A.IsEigenvalueEnumeration α ↔ A.charpoly = ∏ i, (X - C (α i)) := by
  rw [isEigenvalueEnumeration_iff_isRootEnumeration]
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, Function.comp_def] using
    A.charpoly_monic.isRootEnumeration_algebraMap_comp_iff
      A.charpoly_natDegree_eq_dim.le (Function.injective_id : Function.Injective (algebraMap R R))
      (d := α)

/-- Every entry of an eigenvalue enumeration is a root of the characteristic polynomial. -/
@[simp]
theorem IsEigenvalueEnumeration.eval_charpoly {A : Matrix n n R} {α : n → R}
    (h : A.IsEigenvalueEnumeration α) (i : n) : A.charpoly.eval (α i) = 0 := by
  simpa only [coe_aeval_eq_eval] using
    Polynomial.IsRootEnumeration.aeval_eq_zero
      (isEigenvalueEnumeration_iff_isRootEnumeration.mp h) i

/-- The diagonal entries enumerate the eigenvalues of a diagonal matrix. -/
@[simp]
theorem isEigenvalueEnumeration_diagonal (d : n → R) :
    (diagonal d).IsEigenvalueEnumeration d := by
  rw [isEigenvalueEnumeration_iff_charpoly_eq_prod, charpoly_diagonal]

/-- Scaling a matrix scales its eigenvalue enumerations. -/
theorem IsEigenvalueEnumeration.smul {A : Matrix n n R} {α : n → R}
    (h : A.IsEigenvalueEnumeration α) (c : R) : (c • A).IsEigenvalueEnumeration (c • α) :=
  isEigenvalueEnumeration_iff_charpoly_eq_prod.2
    (charpoly_smul_eq_prod_X_sub_C (isEigenvalueEnumeration_iff_charpoly_eq_prod.1 h) c)

/-- A matrix has the eigenvalues `b, 0, …, 0` exactly when its characteristic polynomial is
`(X - b) X ^ k`. -/
theorem isEigenvalueEnumeration_cons_zero_iff {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    {b : R} : A.IsEigenvalueEnumeration (Fin.cons b 0) ↔ A.charpoly = (X - C b) * X ^ k := by
  rw [isEigenvalueEnumeration_iff_charpoly_eq_prod, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, map_zero, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The rank-one matrix `u vᵀ` has the eigenvalues `u ⬝ᵥ v, 0, …, 0`. -/
theorem isEigenvalueEnumeration_vecMulVec {k : ℕ} (u v : Fin (k + 1) → R) :
    (vecMulVec u v).IsEigenvalueEnumeration (Fin.cons (u ⬝ᵥ v) 0) := by
  rw [isEigenvalueEnumeration_cons_zero_iff, charpoly_vecMulVec]
  simp only [Fintype.card_fin, add_tsub_cancel_right, smul_eq_C_mul]
  ring

/-- The diagonal entries enumerate the eigenvalues of an upper triangular matrix. -/
theorem IsUpperTriangular.isEigenvalueEnumeration_diag [LinearOrder n] {A : Matrix n n R}
    (h : A.IsUpperTriangular) : A.IsEigenvalueEnumeration (diag A) := by
  rw [isEigenvalueEnumeration_iff_charpoly_eq_prod]
  simpa only [diag] using charpoly_of_isUpperTriangular A h

/-- Transposing a matrix preserves its eigenvalue enumerations. -/
@[simp]
theorem isEigenvalueEnumeration_transpose_iff {A : Matrix n n R} {α : n → R} :
    Aᵀ.IsEigenvalueEnumeration α ↔ A.IsEigenvalueEnumeration α := by
  rw [isEigenvalueEnumeration_iff_isRootEnumeration, charpoly_transpose,
    isEigenvalueEnumeration_iff_isRootEnumeration]

/-- The diagonal entries enumerate the eigenvalues of a lower triangular matrix. -/
theorem IsLowerTriangular.isEigenvalueEnumeration_diag [LinearOrder n] {A : Matrix n n R}
    (h : A.IsLowerTriangular) : A.IsEigenvalueEnumeration (diag A) := by
  simpa only [isEigenvalueEnumeration_transpose_iff, diag_transpose] using
    (IsUpperTriangular.isEigenvalueEnumeration_diag (A := Aᵀ) h.transpose)

/-- Conjugation by an invertible matrix preserves eigenvalue enumerations. -/
@[simp]
theorem isEigenvalueEnumeration_units_conj_iff (U : (Matrix n n R)ˣ) {A : Matrix n n R}
    {α : n → R} :
    (U.val * A * U.val⁻¹).IsEigenvalueEnumeration α ↔ A.IsEigenvalueEnumeration α := by
  rw [isEigenvalueEnumeration_iff_isRootEnumeration, charpoly_units_conj,
    isEigenvalueEnumeration_iff_isRootEnumeration]

/-- Conjugation by the inverse of an invertible matrix preserves eigenvalue enumerations. -/
@[simp]
theorem isEigenvalueEnumeration_units_conj'_iff (U : (Matrix n n R)ˣ) {A : Matrix n n R}
    {α : n → R} :
    (U.val⁻¹ * A * U.val).IsEigenvalueEnumeration α ↔ A.IsEigenvalueEnumeration α := by
  rw [isEigenvalueEnumeration_iff_isRootEnumeration, charpoly_units_conj',
    isEigenvalueEnumeration_iff_isRootEnumeration]

/-- An injective ring homomorphism between domains preserves and reflects eigenvalue enumerations.
For instance, an enumeration may be tested over the field of fractions. -/
theorem isEigenvalueEnumeration_map_iff {S : Type*} [CommRing S] [IsDomain S] {φ : R →+* S}
    (hφ : Function.Injective φ) {A : Matrix n n R} {α : n → R} :
    (A.map φ).IsEigenvalueEnumeration (φ ∘ α) ↔ A.IsEigenvalueEnumeration α := by
  rw [isEigenvalueEnumeration_iff_charpoly_eq_prod, isEigenvalueEnumeration_iff_charpoly_eq_prod,
    charpoly_map, ← (Polynomial.map_injective φ hφ).eq_iff]
  simp [Polynomial.map_prod]

/-- If `α` enumerates the eigenvalues of `A`, then the characteristic polynomial of `A`
splits. -/
theorem IsEigenvalueEnumeration.splits {A : Matrix n n R} {α : n → R}
    (h : A.IsEigenvalueEnumeration α) : A.charpoly.Splits := by
  simpa only [Algebra.algebraMap_self, Polynomial.map_id] using
    Polynomial.IsRootEnumeration.splits h (by simp [charpoly_natDegree_eq_dim])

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

end CommRing

section Field

variable [Field K]

/-- Every square matrix over an algebraically closed field has an enumeration of its
eigenvalues. -/
theorem exists_isEigenvalueEnumeration [IsAlgClosed K] (A : Matrix n n K) :
    ∃ α, A.IsEigenvalueEnumeration α :=
  exists_isRootEnumeration_charpoly (E := K) A

/-- **Reduction to eigenvalues over a commutative ring.** Every square matrix is the image of the
generic matrix, whose coefficient ring `ℤ[Xᵢⱼ]` embeds in an algebraically closed field, where the
eigenvalues have an enumeration. So an identity that is compatible with ring homomorphisms can be
proved in terms of eigenvalues. -/
theorem exists_map_eq_and_isEigenvalueEnumeration [CommRing R] (A : Matrix n n R) :
    ∃ (G : Matrix n n (MvPolynomial (n × n) ℤ)) (f : MvPolynomial (n × n) ℤ →+* R)
      (g : MvPolynomial (n × n) ℤ →+*
        AlgebraicClosure (FractionRing (MvPolynomial (n × n) ℤ))) (α : n → _),
      G.map f = A ∧ Function.Injective g ∧ (G.map g).IsEigenvalueEnumeration α := by
  let P := MvPolynomial (n × n) ℤ
  let g := algebraMap P (AlgebraicClosure (FractionRing P))
  have := FaithfulSMul.trans P (FractionRing P) (AlgebraicClosure (FractionRing P))
  obtain ⟨α, hα⟩ := exists_isEigenvalueEnumeration ((mvPolynomialX n n ℤ).map g)
  exact ⟨_, MvPolynomial.eval₂Hom (Int.castRingHom R) fun p ↦ A p.1 p.2, g, α,
    mvPolynomialX_map_eval₂ _ A,
    FaithfulSMul.algebraMap_injective P _, hα⟩

/-- Over a field, the values of an enumeration of the eigenvalues of `A` form the spectrum
of `A`. -/
theorem IsEigenvalueEnumeration.range_eq_spectrum {A : Matrix n n K} {α : n → K}
    (h : A.IsEigenvalueEnumeration α) : Set.range α = spectrum K A := by
  ext z
  rw [Polynomial.IsRootEnumeration.range_eq_rootSet h, mem_rootSet_of_ne A.charpoly_monic.ne_zero,
    coe_aeval_eq_eval, mem_spectrum_iff_isRoot_charpoly, IsRoot.def]

end Field

end Matrix
