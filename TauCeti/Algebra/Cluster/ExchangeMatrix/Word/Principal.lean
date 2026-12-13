/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Compatibility
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic

/-!
# Principal exchange matrices along mutation words

The c-matrix records the frozen rows of the mutated principal extension. Its
columns mutate using the corresponding mutable row of the exchange matrix.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, §3.
-/

public section

namespace TauCeti.ExchangeMatrix

open Matrix

variable {K : Type*} [DecidableEq K] (B : ExchangeMatrix (Function.Embedding.refl K))

/-- The frozen block of the principal matrix after a word, whose columns are the c-vectors. -/
def cMatrix (w : List K) : Matrix K K ℤ :=
  (B.principalExtension.mutationWord w).matrix.submatrix Sum.inr id

/-- Read a c-matrix entry from the corresponding frozen row. -/
theorem cMatrix_apply (w : List K) (i j : K) :
    B.cMatrix w i j = (B.principalExtension.mutationWord w).matrix (Sum.inr i) j :=
  (rfl)

/-- The initial principal frozen block is the identity. -/
@[simp]
theorem cMatrix_nil : B.cMatrix [] = 1 := by
  ext i j
  simp [cMatrix_apply]

/-- The mutated principal extension has the mutated exchange matrix above the c-matrix. -/
theorem principalExtension_mutationWord_matrix_eq_fromRows (w : List K) :
    (B.principalExtension.mutationWord w).matrix =
      fromRows (B.mutationWord w).matrix (B.cMatrix w) := by
  have hm := congrArg ExchangeMatrix.matrix
    (B.principalExtension.principal_mutationWord w)
  rw [principal_principalExtension] at hm
  ext (i | i) j
  · simpa only [principal_matrix, submatrix_apply, id_eq, fromRows_apply_inl,
      Function.Embedding.inl_apply] using
      congrArg (fun M : Matrix K K ℤ ↦ M i j) hm
  · simp [cMatrix_apply]

/-- Mutating in direction `k` negates the corresponding c-vector. -/
@[simp]
theorem cMatrix_col_append_singleton_self (w : List K) (k : K) :
    (B.cMatrix (w ++ [k])).col k = -(B.cMatrix w).col k := by
  funext i
  simp only [col_apply, Pi.neg_apply, cMatrix_apply, mutationWord_append, mutationWord_cons,
    mutationWord_nil, mutation_matrix, matrixMutation_apply_col]

/-- The first mutation in direction `k` turns the `k`-th c-vector into `-e_k`. -/
theorem cMatrix_col_singleton_self (k : K) :
    (B.cMatrix [k]).col k = -Pi.single k 1 := by
  have h := B.cMatrix_col_append_singleton_self [] k
  rw [List.nil_append, cMatrix_nil] at h
  rw [h]
  ext i
  simp [Matrix.one_apply, Pi.single_apply]

/-- Every other c-vector changes by the matrix mutation correction from the mutated column
and the selected mutable row. -/
theorem cMatrix_col_append_singleton_of_ne (w : List K) {j k : K} (h : j ≠ k) :
    (B.cMatrix (w ++ [k])).col j =
      (B.cMatrix w).col j +
        (fun i ↦ (B.cMatrix w i k)⁺ * ((B.mutationWord w).matrix k j)⁺) -
        (fun i ↦ (B.cMatrix w i k)⁻ * ((B.mutationWord w).matrix k j)⁻) := by
  funext i
  simp only [col_apply, Pi.add_apply, Pi.sub_apply, cMatrix_apply, mutationWord_append,
    mutationWord_cons, mutationWord_nil, mutation_matrix]
  rw [matrixMutation_apply_of_ne (by simp) h, B.principalExtension_mutationWord_matrix_eq_fromRows]
  simp only [Function.Embedding.inl_apply, fromRows_apply_inl, fromRows_apply_inr, cMatrix_apply]

end TauCeti.ExchangeMatrix
