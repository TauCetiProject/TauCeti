/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Compatibility
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Grading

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
  B.principalExtension.mutateDegreeWord
    (Matrix.toLin Finsupp.basisSingleOne (Pi.basisFun ℤ K)
      (fromCols (1 : Matrix K K ℤ) (-B.matrix))) w

/-- Adjoining a direction to a word transports the grading through that last mutation. -/
theorem principalDegree_append_singleton (w : List K) (k : K) :
    B.principalDegree (w ++ [k]) =
      (B.principalExtension.mutationWord w).mutateDegree k (B.principalDegree w) := by
  simp [principalDegree, mutateDegreeWord_append]

/-- At every word the degree of a principal frozen coordinate is its original degree. -/
@[simp]
theorem principalDegree_single_inr (w : List K) (j : K) :
    B.principalDegree w (Finsupp.single (Sum.inr j) 1) = -(B.matrix.col j) := by
  rw [principalDegree, mutateDegreeWord_single_of_notMem_range]
  · ext i
    have h := congrFun (Matrix.repr_toLin Finsupp.basisSingleOne (Pi.basisFun ℤ K)
      (fromCols (1 : Matrix K K ℤ) (-B.matrix)) (Finsupp.single (Sum.inr j) 1)) i
    simpa only [Pi.basisFun_repr, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
      Finsupp.single_eq_pi_single, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, Pi.neg_apply] using h
  · rintro ⟨i, hi⟩
    exact Sum.inl_ne_inr hi

/-- The matrix of principal g-vectors. Column `j` is the transported degree
of the mutable variable at `j`. -/
noncomputable def gMatrix (w : List K) : Matrix K K ℤ :=
  Matrix.of fun i j ↦ B.principalDegree w (Finsupp.single (Sum.inl j) 1) i

/-- The frozen block of the principal matrix after a word, whose columns are the c-vectors. -/
def cMatrix (w : List K) : Matrix K K ℤ :=
  (B.principalExtension.mutationWord w).matrix.submatrix Sum.inr id

/-- A g-matrix column is the degree assigned to its mutable basis exponent. -/
theorem gMatrix_col (w : List K) (j : K) :
    (B.gMatrix w).col j = B.principalDegree w (Finsupp.single (Sum.inl j) 1) :=
  (rfl)

omit [Fintype K] in
/-- Read a c-matrix entry from the corresponding frozen row. -/
@[simp]
theorem cMatrix_apply (w : List K) (i j : K) :
    B.cMatrix w i j = (B.principalExtension.mutationWord w).matrix (Sum.inr i) j :=
  (rfl)

/-- The complete degree matrix has the g-matrix in the mutable block and
the negative initial exchange matrix in the frozen block. -/
theorem toMatrix_principalDegree (w : List K) :
    LinearMap.toMatrix Finsupp.basisSingleOne (Pi.basisFun ℤ K) (B.principalDegree w) =
      fromCols (B.gMatrix w) (-B.matrix) := by
  ext i (j | j)
  · simp [LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne, gMatrix]
  · simp [LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne, Matrix.col_apply]

/-- The initial g-vectors form the standard basis. -/
@[simp]
theorem gMatrix_nil : B.gMatrix [] = 1 := by
  have h := B.toMatrix_principalDegree []
  simp only [principalDegree, mutateDegreeWord_nil, LinearMap.toMatrix_toLin] at h
  exact congrArg (fun M : Matrix K (K ⊕ K) ℤ ↦ M.submatrix id Sum.inl) h.symm

omit [Fintype K] in
/-- The initial principal frozen block is the identity. -/
@[simp]
theorem cMatrix_nil : B.cMatrix [] = 1 := by
  ext i j
  simp

/-- The principal degree map annihilates each extended exchange column at every word. -/
theorem principalDegree_column_eq_zero (w : List K) (j : K) :
    B.principalDegree w
      (Finsupp.equivFunOnFinite.symm ((B.principalExtension.mutationWord w).matrix.col j)) = 0 := by
  have hinit (i : K) : B.principalDegree []
      (Finsupp.equivFunOnFinite.symm (B.principalExtension.matrix.col i)) = 0 := by
    have hmul : fromCols (1 : Matrix K K ℤ) (-B.matrix) * B.principalExtension.matrix = 0 := by
      rw [principalExtension_matrix, Matrix.fromCols_mul_fromRows]
      simp
    ext a
    have h := congrFun (LinearMap.toMatrix_mulVec_repr Finsupp.basisSingleOne (Pi.basisFun ℤ K)
      (B.principalDegree []) (Finsupp.equivFunOnFinite.symm (B.principalExtension.matrix.col i))) a
    rw [B.toMatrix_principalDegree, B.gMatrix_nil] at h
    simpa only [Pi.basisFun_repr, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
      Finsupp.coe_equivFunOnFinite_symm, ← Matrix.col_mul_eq_mulVec_col, hmul, Matrix.col_apply,
      Matrix.zero_apply, Pi.zero_apply] using h.symm
  have hcols (i : K) : B.principalDegree [] (Finsupp.equivFunOnFinite.symm
      (fun a ↦ B.principalExtension.matrix a i / (1 : ℤ))) = 0 := by
    have hc : (fun a ↦ B.principalExtension.matrix a i / (1 : ℤ)) =
        B.principalExtension.matrix.col i := funext fun a ↦ by
      rw [Int.ediv_one, Matrix.col_apply]
    rw [hc]
    exact hinit i
  have h := B.principalExtension.mutateDegreeWord_dividedColumn_eq_zero (B.principalDegree [])
    (1 : K → ℤ) (fun _ ↦ zero_lt_one) (fun _ _ ↦ one_dvd _) hcols w j
  have hc : (fun i ↦ (B.principalExtension.mutationWord w).matrix i j / (1 : ℤ)) =
      (B.principalExtension.mutationWord w).matrix.col j := funext fun i ↦ by
    rw [Int.ediv_one, Matrix.col_apply]
  simpa only [principalDegree, mutateDegreeWord_nil, Pi.one_apply, hc] using h

omit [Fintype K] in
private theorem principalExtension_mutationWord_matrix (w : List K) :
    (B.principalExtension.mutationWord w).matrix =
      fromRows (B.mutationWord w).matrix (B.cMatrix w) := by
  have hm := congrArg ExchangeMatrix.matrix
    (B.principalExtension.principal_mutationWord w)
  rw [principal_principalExtension] at hm
  ext (i | i) j
  · have hin : (Function.Embedding.inl : K ↪ K ⊕ K) i = Sum.inl i := rfl
    simpa only [principal_matrix, submatrix_apply, id_eq, fromRows_apply_inl, hin] using
      congrArg (fun M : Matrix K K ℤ ↦ M i j) hm
  · simp

/-- The mutable exchange matrix and the principal c- and g-matrices satisfy
`Gₜ Bₜ = B₀ Cₜ` along every word. -/
theorem gMatrix_mul_mutationWord_eq (w : List K) :
    B.gMatrix w * (B.mutationWord w).matrix = B.matrix * B.cMatrix w := by
  have hzero : fromCols (B.gMatrix w) (-B.matrix) *
      (B.principalExtension.mutationWord w).matrix = 0 := by
    ext i j
    have h := congrFun (LinearMap.toMatrix_mulVec_repr Finsupp.basisSingleOne (Pi.basisFun ℤ K)
      (B.principalDegree w) (Finsupp.equivFunOnFinite.symm
        ((B.principalExtension.mutationWord w).matrix.col j))) i
    simpa only [B.toMatrix_principalDegree, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
      Finsupp.coe_equivFunOnFinite_symm, ← Matrix.col_mul_eq_mulVec_col, Matrix.col_apply,
      B.principalDegree_column_eq_zero, map_zero, Finsupp.zero_apply, Matrix.zero_apply] using h
  rw [B.principalExtension_mutationWord_matrix, Matrix.fromCols_mul_fromRows, Matrix.neg_mul,
    ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact hzero

/-- Mutating in direction `k` leaves every other g-vector unchanged. -/
@[simp]
theorem gMatrix_col_append_singleton_of_ne (w : List K) {j k : K} (h : j ≠ k) :
    (B.gMatrix (w ++ [k])).col j = (B.gMatrix w).col j := by
  simp [gMatrix_col, principalDegree_append_singleton, mutateDegree_single_of_ne, h]

/-- The principal g-vector recurrence. The mutable positive column is weighted by the
current g-matrix and the frozen positive column by the negative initial exchange matrix. -/
theorem gMatrix_col_append_singleton_self (w : List K) (k : K) :
    (B.gMatrix (w ++ [k])).col k =
      B.gMatrix w *ᵥ (fun i ↦ ((B.mutationWord w).matrix i k)⁺) -
        B.matrix *ᵥ (fun i ↦ (B.cMatrix w i k)⁺) - (B.gMatrix w).col k := by
  have hin : (Function.Embedding.inl : K ↪ K ⊕ K) k = Sum.inl k := rfl
  have hdpos := mutateDegree_single_self_of_column_eq_zero _ _ _
    (B.principalDegree_column_eq_zero w k)
  rw [hin] at hdpos
  rw [gMatrix_col, principalDegree_append_singleton, hdpos, ← gMatrix_col]
  congr 1
  let a : K ⊕ K → ℤ := fun i ↦ ((B.principalExtension.mutationWord w).matrix i k)⁺
  have hs : a ∘ Sum.inl = fun i ↦ ((B.mutationWord w).matrix i k)⁺ := by
    funext i
    simp only [Function.comp_apply, a, B.principalExtension_mutationWord_matrix, fromRows_apply_inl]
  have hd := LinearMap.toMatrix_mulVec_repr Finsupp.basisSingleOne (Pi.basisFun ℤ K)
    (B.principalDegree w) (Finsupp.equivFunOnFinite.symm a)
  ext i
  have hf : a ∘ Sum.inr = fun j ↦ (B.cMatrix w j k)⁺ := rfl
  simpa only [toMatrix_principalDegree, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
    Finsupp.coe_equivFunOnFinite_symm, Matrix.fromCols_mulVec, hs, hf, Matrix.neg_mulVec,
    ← sub_eq_add_neg, Pi.basisFun_repr, a] using (congrFun hd i).symm

end TauCeti.ExchangeMatrix
