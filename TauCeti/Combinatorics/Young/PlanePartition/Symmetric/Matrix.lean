/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.PlanePartition.Matrix

/-!
# Symmetric plane partitions as symmetric matrices of natural numbers

A plane partition is symmetric if and only if its matrix is
(`TauCeti.PlanePartition.isSymmetric_iff_matrixEquiv`). So the symmetric plane partitions with at
most `r` rows correspond to the symmetric `r × r` matrices `A` of natural numbers, in such a way
that the plane partition of `A` has trace `∑ A (i, j)` and size `∑ A (i, j) * (i + j + 1)`. A
symmetric matrix is determined by its entries on and above the diagonal, and an entry above the
diagonal counts twice in these sums, so the generating function of the symmetric plane partitions
by trace and size is a product over the pairs `i ≤ j`.

## Main definitions

* `TauCeti.PlanePartition.symmetricMatrixEquiv r`: the equivalence.

## Main results

* `TauCeti.PlanePartition.trace_eq_degree_symmetricMatrixEquiv`,
  `TauCeti.PlanePartition.size_eq_weight_symmetricMatrixEquiv`: the trace and the size in terms of
  the matrix.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.20, pp. 370–371, the proof of Theorem 7.20.4.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0, file
  `EnumerativeCombinatorics/PlanePartition/Symmetric.lean`. The statements correspond to
  `symmPlanePartitionEquivSymmMat` and `trace_size_numRows_symmPlanePartitionEquivSymmMat`, which
  have no bound on the rows of the plane partitions in the equivalence. The equivalence is
  constructed differently there, from a content-preserving bijection between reverse and ordinary
  semistandard tableaux; here it is a restriction of `TauCeti.PlanePartition.matrixEquiv`.
-/

public section

namespace TauCeti

namespace PlanePartition

variable {r : ℕ}

/-- **Symmetric plane partitions as symmetric matrices**: the restriction of
`TauCeti.PlanePartition.matrixEquiv` to the symmetric plane partitions with at most `r` rows, which
have as many columns as rows, and the symmetric `r × r` matrices of natural numbers. -/
noncomputable def symmetricMatrixEquiv (r : ℕ) :
    {π : PlanePartition // π.IsSymmetric ∧ π.numRows ≤ r} ≃
      {A : Fin r × Fin r →₀ ℕ // ∀ i j, A (i, j) = A (j, i)} :=
  (Equiv.subtypeEquivRight fun π => by
      rw [and_comm]
      exact and_congr_left fun h => by rw [← h.numRows_eq_numCols, and_self]).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ IsSymmetric).symm.trans <|
      (matrixEquiv r r).subtypeEquiv isSymmetric_iff_matrixEquiv

/-- The symmetric matrix of a symmetric plane partition is its matrix as a plane partition with at
most `r` rows and at most `r` columns. -/
@[simp]
theorem val_symmetricMatrixEquiv_apply
    (π : {π : PlanePartition // π.IsSymmetric ∧ π.numRows ≤ r}) :
    (symmetricMatrixEquiv r π).val =
      matrixEquiv r r ⟨π.val, π.property.2,
        π.property.1.numRows_eq_numCols.symm.trans_le π.property.2⟩ :=
  (rfl)

/-- The symmetric plane partition of a symmetric matrix is its plane partition as an `r × r`
matrix. -/
@[simp]
theorem val_symmetricMatrixEquiv_symm_apply
    (A : {A : Fin r × Fin r →₀ ℕ // ∀ i j, A (i, j) = A (j, i)}) :
    ((symmetricMatrixEquiv r).symm A).val = ((matrixEquiv r r).symm A.val).val :=
  (rfl)

/-- The trace of a symmetric plane partition is the sum of the entries of its matrix. -/
theorem trace_eq_degree_symmetricMatrixEquiv
    (π : {π : PlanePartition // π.IsSymmetric ∧ π.numRows ≤ r}) :
    π.val.trace = (symmetricMatrixEquiv r π).val.degree := by
  rw [val_symmetricMatrixEquiv_apply, ← trace_eq_degree_matrixEquiv]

/-- The size of a symmetric plane partition is the sum of the entries of its matrix, the entry at
`(i, j)` having weight `i + j + 1`. -/
theorem size_eq_weight_symmetricMatrixEquiv
    (π : {π : PlanePartition // π.IsSymmetric ∧ π.numRows ≤ r}) :
    π.val.size =
      Finsupp.weight (fun p => (p.1 + p.2 + 1 : ℕ)) (symmetricMatrixEquiv r π).val := by
  rw [val_symmetricMatrixEquiv_apply, ← size_eq_weight_matrixEquiv]

end PlanePartition

end TauCeti
