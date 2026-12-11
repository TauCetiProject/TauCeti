/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Grading
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Principal

import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Principal g-vectors

The principal grading assigns the initial mutable variables the standard basis vectors and
the frozen variables the negatives of the columns of the initial exchange matrix. Transporting
these degrees along a mutation word gives the g-vectors as the mutable coordinate degrees.
The matrix relation `Gₜ Bₜ = B₀ Cₜ` and the degree recurrence are valid before any
sign-coherence assertion about the frozen columns.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, §6, Proposition 6.6.
-/

public section

namespace TauCeti.ExchangeMatrix

open Matrix

variable {K : Type*} [Fintype K] [DecidableEq K]
  (B : ExchangeMatrix (Function.Embedding.refl K))

/-- The grading map at a word in the principal pattern, initiated by the block row
`(1 | -B)` on the mutable and frozen exponents. -/
noncomputable def principalDegree (w : List K) : (K ⊕ K →₀ ℤ) →ₗ[ℤ] (K → ℤ) :=
  B.principalExtension.degreeMutationWord
    (Matrix.toLin Finsupp.basisSingleOne (Pi.basisFun ℤ K)
      (fromCols (1 : Matrix K K ℤ) (-B.matrix))) w

/-- The initial degree map is represented by the block row `(1 | -B)`. -/
@[simp]
theorem principalDegree_nil :
    B.principalDegree [] = Matrix.toLin Finsupp.basisSingleOne (Pi.basisFun ℤ K)
      (fromCols (1 : Matrix K K ℤ) (-B.matrix)) := by
  rw [principalDegree, degreeMutationWord_nil]

/-- Adjoining a direction to a word transports the grading through that last mutation. -/
theorem principalDegree_append_singleton (w : List K) (k : K) :
    B.principalDegree (w ++ [k]) =
      (B.principalExtension.mutationWord w).degreeMutation k (B.principalDegree w) := by
  simp [principalDegree]

/-- At every word the degree of a principal frozen coordinate is its original degree. -/
@[simp]
theorem principalDegree_single_inr (w : List K) (j : K) :
    B.principalDegree w (Finsupp.single (Sum.inr j) 1) = -(B.matrix.col j) := by
  rw [principalDegree, degreeMutationWord_single_of_notMem_range]
  · rw [Matrix.toLin_basisSingleOne_apply]
    ext i
    simp only [Pi.basisFun_equivFun, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
      Finsupp.single_eq_pi_single, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, Pi.neg_apply]
  · rintro ⟨i, hi⟩
    exact Sum.inl_ne_inr hi

/-- The matrix of principal g-vectors. Column `j` is the transported degree
of the mutable variable at `j`. -/
noncomputable def gMatrix (w : List K) : Matrix K K ℤ :=
  Matrix.of fun i j ↦ B.principalDegree w (Finsupp.single (Sum.inl j) 1) i

/-- Read a g-matrix entry from the degree assigned to the corresponding mutable exponent. -/
theorem gMatrix_apply (w : List K) (i j : K) :
    B.gMatrix w i j = B.principalDegree w (Finsupp.single (Sum.inl j) 1) i :=
  (rfl)

/-- A g-matrix column is the degree assigned to its mutable basis exponent. -/
theorem gMatrix_col (w : List K) (j : K) :
    (B.gMatrix w).col j = B.principalDegree w (Finsupp.single (Sum.inl j) 1) :=
  (rfl)

/-- The complete degree matrix has the g-matrix in the mutable block and
the negative initial exchange matrix in the frozen block. -/
theorem toMatrix_principalDegree (w : List K) :
    LinearMap.toMatrix Finsupp.basisSingleOne (Pi.basisFun ℤ K) (B.principalDegree w) =
      fromCols (B.gMatrix w) (-B.matrix) := by
  ext i (j | j)
  · simp [LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne, gMatrix_apply]
  · simp [LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne, Matrix.col_apply]

/-- The initial g-vectors form the standard basis. -/
@[simp]
theorem gMatrix_nil : B.gMatrix [] = 1 := by
  have h := B.toMatrix_principalDegree []
  simp only [principalDegree_nil, LinearMap.toMatrix_toLin] at h
  ext i j
  have hentry := congrArg (fun M : Matrix K (K ⊕ K) ℤ ↦ M i (Sum.inl j)) h.symm
  simpa only [fromCols_apply_inl] using hentry

/-- Evaluate the principal degree of an exponent by multiplying by the full degree matrix. -/
theorem principalDegree_apply_equivFunOnFinite_symm (w : List K) (v : K ⊕ K → ℤ) :
    B.principalDegree w (Finsupp.equivFunOnFinite.symm v) =
      fromCols (B.gMatrix w) (-B.matrix) *ᵥ v := by
  have h := Matrix.toLin_basisSingleOne_apply
    (LinearMap.toMatrix Finsupp.basisSingleOne (Pi.basisFun ℤ K) (B.principalDegree w))
    (Pi.basisFun ℤ K) (Finsupp.equivFunOnFinite.symm v)
  rw [Matrix.toLin_toMatrix, B.toMatrix_principalDegree] at h
  simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    Finsupp.coe_equivFunOnFinite_symm] using h

/-- The principal degree map annihilates each extended exchange column at every word. -/
theorem principalDegree_column_eq_zero (w : List K) (j : K) :
    B.principalDegree w
      (Finsupp.equivFunOnFinite.symm ((B.principalExtension.mutationWord w).matrix.col j)) = 0 := by
  have hinit (i : K) : B.principalDegree []
      (Finsupp.equivFunOnFinite.symm (B.principalExtension.matrix.col i)) = 0 := by
    have hmul : fromCols (1 : Matrix K K ℤ) (-B.matrix) * B.principalExtension.matrix = 0 := by
      rw [principalExtension_matrix, Matrix.fromCols_mul_fromRows]
      simp
    rw [B.principalDegree_apply_equivFunOnFinite_symm, B.gMatrix_nil,
      ← Matrix.col_mul_eq_mulVec_col, hmul, Matrix.col_zero, Pi.zero_apply]
  simpa only [principalDegree, degreeMutationWord_nil] using
    B.principalExtension.degreeMutationWord_column_eq_zero (B.principalDegree []) hinit w j

/-- The mutable exchange matrix and the principal c- and g-matrices satisfy
`Gₜ Bₜ = B₀ Cₜ` along every word. -/
theorem gMatrix_mul_mutationWord_matrix_eq (w : List K) :
    B.gMatrix w * (B.mutationWord w).matrix = B.matrix * B.cMatrix w := by
  have hzero : fromCols (B.gMatrix w) (-B.matrix) *
      (B.principalExtension.mutationWord w).matrix = 0 := by
    apply Matrix.ext_col
    intro j
    rw [Matrix.col_mul_eq_mulVec_col, ← B.principalDegree_apply_equivFunOnFinite_symm,
      B.principalDegree_column_eq_zero, Matrix.col_zero, Pi.zero_apply]
  rw [B.principalExtension_mutationWord_matrix_eq_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact hzero

/-- Mutating in direction `k` leaves every other g-vector unchanged. -/
@[simp]
theorem gMatrix_col_append_singleton_of_ne (w : List K) {j k : K} (h : j ≠ k) :
    (B.gMatrix (w ++ [k])).col j = (B.gMatrix w).col j := by
  simp [gMatrix_col, principalDegree_append_singleton, degreeMutation_single_of_ne, h]

/-- The principal g-vector recurrence. The mutable positive column is weighted by the
current g-matrix and the frozen positive column by the negative initial exchange matrix. -/
theorem gMatrix_col_append_singleton_self (w : List K) (k : K) :
    (B.gMatrix (w ++ [k])).col k =
      B.gMatrix w *ᵥ (fun i ↦ ((B.mutationWord w).matrix i k)⁺) -
        B.matrix *ᵥ (fun i ↦ (B.cMatrix w i k)⁺) - (B.gMatrix w).col k := by
  have hdpos := degreeMutation_single_self_of_column_eq_zero _ _ _
    (B.principalDegree_column_eq_zero w k)
  rw [Function.Embedding.inl_apply] at hdpos
  rw [gMatrix_col, principalDegree_append_singleton, hdpos, ← gMatrix_col]
  congr 1
  let a : K ⊕ K → ℤ := fun i ↦ ((B.principalExtension.mutationWord w).matrix i k)⁺
  have hs : a ∘ Sum.inl = fun i ↦ ((B.mutationWord w).matrix i k)⁺ := by
    funext i
    simp only [Function.comp_apply, a, B.principalExtension_mutationWord_matrix_eq_fromRows,
      fromRows_apply_inl]
  have hf : a ∘ Sum.inr = fun i ↦ (B.cMatrix w i k)⁺ := by
    funext i
    simp only [Function.comp_apply, a, cMatrix_apply]
  rw [B.principalDegree_apply_equivFunOnFinite_symm w a, Matrix.fromCols_mulVec, hs, hf,
    Matrix.neg_mulVec, ← sub_eq_add_neg]

/-- Entrywise, the positive part of column `k` of the identity matrix is the standard basis
vector `e_k`. -/
theorem _root_.Matrix.posPart_one_apply {n α : Type*} [DecidableEq n] [Ring α] [LinearOrder α]
    [IsOrderedRing α] (i k : n) : ((1 : Matrix n n α) i k)⁺ = (Pi.single k 1 : n → α) i := by
  rw [posPart_eq_self.mpr (by rw [Matrix.one_apply]; split_ifs <;> simp), Matrix.one_apply,
    Pi.single_apply]

/-- The negative part of every entry of the identity matrix is zero. -/
theorem _root_.Matrix.negPart_one_apply {n α : Type*} [DecidableEq n] [Ring α] [LinearOrder α]
    [IsOrderedRing α] (i k : n) : ((1 : Matrix n n α) i k)⁻ = 0 :=
  negPart_eq_zero.mpr (by rw [Matrix.one_apply]; split_ifs <;> simp)

/-- The first mutation in direction `k` gives the g-vector `[-b_{•k}]_+ - e_k`. -/
theorem gMatrix_col_singleton_self (k : K) :
    (B.gMatrix [k]).col k = (fun i ↦ (B.matrix i k)⁻) - Pi.single k 1 := by
  have h := B.gMatrix_col_append_singleton_self [] k
  rw [List.nil_append, gMatrix_nil, cMatrix_nil, Matrix.one_mulVec] at h
  simp only [Matrix.posPart_one_apply] at h
  rw [mulVec_single_one, mutationWord_nil] at h
  rw [h]
  ext i
  simp only [Pi.sub_apply, col_apply, Matrix.one_apply, Pi.single_apply]
  have := posPart_sub_negPart (B.matrix i k)
  omega

end TauCeti.ExchangeMatrix
