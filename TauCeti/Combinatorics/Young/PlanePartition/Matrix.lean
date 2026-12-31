/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.PlanePartition.Merge
public import TauCeti.Combinatorics.Young.Schensted.ReverseTableau
import TauCeti.Data.Finsupp.Weight

/-!
# Plane partitions as matrices of natural numbers

The plane partitions with at most `r` rows and at most `c` columns correspond to the `r × c`
matrices `A` of natural numbers, in such a way that the plane partition of `A` has trace
`∑ A (i, j)` and size `∑ A (i, j) * (i + j + 1)`. So the generating function of these plane
partitions by trace and size is the product over the entries of the matrix of geometric series with
ratio `q x ^ (i + j + 1)`.

A plane partition is the merge of a unique pair of reverse semistandard tableaux of a common shape,
with entries smaller than `c` and than `r` (`TauCeti.BoundedReverseSSYT.mergeEquiv`), and these
pairs correspond to the matrices by the Robinson--Schensted--Knuth correspondence with reverse
tableaux (`TauCeti.reverseRSKMatrixEquiv`). Transposing the plane partition transposes the matrix,
so the symmetric plane partitions correspond to the symmetric matrices.

The matrices are written as finitely supported functions `Fin r × Fin c →₀ ℕ`, so that the trace is
a degree (`Finsupp.degree`) and the size a weight (`Finsupp.weight`), as for exponent vectors of
monomials.

## Main definitions

* `TauCeti.PlanePartition.matrixEquiv r c`: the equivalence for plane partitions with at most `r`
  rows and at most `c` columns.

## Main results

* `TauCeti.PlanePartition.trace_eq_degree_matrixEquiv`,
  `TauCeti.PlanePartition.size_eq_weight_matrixEquiv`: the trace and the size in terms of the
  matrix.
* `Finsupp.trace_matrixEquiv_symm`, `Finsupp.size_matrixEquiv_symm`: the trace and the size of the
  plane partition of a matrix.
* `TauCeti.PlanePartition.matrixEquiv_transpose`: the matrix of the transpose is the
  transposed matrix.
* `TauCeti.PlanePartition.isSymmetric_iff_matrixEquiv`: a plane partition is symmetric if and only
  if its matrix is.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.20, pp. 366–368, the proof of Theorem 7.20.1.
* E. A. Bender and D. E. Knuth, *Enumeration of plane partitions*, J. Combin. Theory Ser. A 13
  (1972), 40–54.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. The inverse of
  `TauCeti.PlanePartition.matrixEquiv` is a half turn of the matrix followed by the bijection
  `matrixToPlanePartitionRC` of `EnumerativeCombinatorics/PlanePartition/RowColumnBound.lean`. The
  trace and the size correspond to its `RSKPiPrimeCorr.mem_and_trace_and_size`.
-/

public section

namespace TauCeti

namespace PlanePartition

variable {r c : ℕ}

/-- **Plane partitions as matrices**: the plane partitions with at most `r` rows and at most `c`
columns correspond to the `r × c` matrices of natural numbers. The plane partition of a matrix is
the merge of its two reverse semistandard tableaux. -/
noncomputable def matrixEquiv (r c : ℕ) :
    {π : PlanePartition // π.numRows ≤ r ∧ π.numCols ≤ c} ≃ (Fin r × Fin c →₀ ℕ) :=
  (BoundedReverseSSYT.mergeEquiv r c).symm.trans <| (reverseRSKMatrixEquiv r c).symm.trans <|
    Matrix.of.symm.trans <| (Equiv.curry _ _ _).symm.trans Finsupp.equivFunOnFinite.symm

/-- The plane partition of a matrix is the merge of the two reverse tableaux of the matrix. -/
theorem _root_.Finsupp.val_matrixEquiv_symm_apply (A : Fin r × Fin c →₀ ℕ) :
    ((matrixEquiv r c).symm A).val =
      (reverseRSKMatrixEquiv r c (.of fun i j => A (i, j))).2.1.val.merge
        (reverseRSKMatrixEquiv r c (.of fun i j => A (i, j))).2.2.val :=
  -- The last three equivalences only rewrite the finitely supported function as a matrix, so
  -- `(matrixEquiv r c).symm A` is by definition the value of `BoundedReverseSSYT.mergeEquiv`.
  BoundedReverseSSYT.val_mergeEquiv_apply _

/-- The entries of the matrix of the merge of two reverse tableaux are those of the matrix with
these reverse tableaux. -/
@[simp]
theorem matrixEquiv_merge {ν : YoungDiagram} (P : BoundedReverseSSYT c ν)
    (Q : BoundedReverseSSYT r ν)
    (h : (P.val.merge Q.val).numRows ≤ r ∧ (P.val.merge Q.val).numCols ≤ c) (i : Fin r)
    (j : Fin c) :
    matrixEquiv r c ⟨P.val.merge Q.val, h⟩ (i, j) =
      (reverseRSKMatrixEquiv r c).symm ⟨ν, P, Q⟩ i j := by
  simp [matrixEquiv]

/-- The trace of the plane partition of a matrix is the sum of the entries of the matrix. -/
@[simp]
theorem _root_.Finsupp.trace_matrixEquiv_symm (A : Fin r × Fin c →₀ ℕ) :
    ((matrixEquiv r c).symm A).val.trace = A.degree := by
  rw [Finsupp.val_matrixEquiv_symm_apply, ReverseSSYT.trace_merge, Finsupp.degree_eq_sum,
    Fintype.sum_prod_type]
  simp

/-- The size of the plane partition of a matrix is the sum of the entries of the matrix, the entry
at `(i, j)` having weight `i + j + 1`. -/
@[simp]
theorem _root_.Finsupp.size_matrixEquiv_symm (A : Fin r × Fin c →₀ ℕ) :
    ((matrixEquiv r c).symm A).val.size =
      Finsupp.weight (fun p => (p.1 + p.2 + 1 : ℕ)) A := by
  rw [Finsupp.val_matrixEquiv_symm_apply, ReverseSSYT.size_merge, Finsupp.weight_prod_eq_sum]
  simp [Finset.sum_add_distrib, mul_add, add_comm]

/-- The trace of a plane partition is the sum of the entries of its matrix. -/
theorem trace_eq_degree_matrixEquiv (π : {π : PlanePartition // π.numRows ≤ r ∧ π.numCols ≤ c}) :
    π.val.trace = (matrixEquiv r c π).degree := by
  rw [← Finsupp.trace_matrixEquiv_symm, Equiv.symm_apply_apply]

/-- The size of a plane partition is the sum of the entries of its matrix, the entry at `(i, j)`
having weight `i + j + 1`. -/
theorem size_eq_weight_matrixEquiv (π : {π : PlanePartition // π.numRows ≤ r ∧ π.numCols ≤ c}) :
    π.val.size = Finsupp.weight (fun p => (p.1 + p.2 + 1 : ℕ)) (matrixEquiv r c π) := by
  rw [← Finsupp.size_matrixEquiv_symm, Equiv.symm_apply_apply]

/-- **Transposing a matrix transposes its plane partition.** -/
@[simp]
theorem _root_.Finsupp.val_matrixEquiv_symm_equivMapDomain_prodComm (A : Fin r × Fin c →₀ ℕ) :
    ((matrixEquiv c r).symm (A.equivMapDomain (.prodComm _ _))).val =
      ((matrixEquiv r c).symm A).val.transpose := by
  have hA : (.of fun i j => A.equivMapDomain (.prodComm _ _) (i, j) : Matrix (Fin c) (Fin r) ℕ) =
      (.of fun i j => A (i, j) : Matrix (Fin r) (Fin c) ℕ).transpose := by
    ext
    simp
  rw [Finsupp.val_matrixEquiv_symm_apply, Finsupp.val_matrixEquiv_symm_apply, hA,
    Matrix.reverseRSKMatrixEquiv_transpose, ReverseSSYT.transpose_merge]

/-- **The matrix of the transpose of a plane partition is the transposed matrix.** -/
@[simp]
theorem matrixEquiv_transpose (π : {π : PlanePartition // π.numRows ≤ r ∧ π.numCols ≤ c})
    (h : π.val.transpose.numRows ≤ c ∧ π.val.transpose.numCols ≤ r) :
    matrixEquiv c r ⟨π.val.transpose, h⟩ =
      (matrixEquiv r c π).equivMapDomain (.prodComm _ _) := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff,
    Finsupp.val_matrixEquiv_symm_equivMapDomain_prodComm, Equiv.symm_apply_apply]

/-- The plane partition of a matrix is symmetric if and only if the matrix is. -/
@[simp]
theorem _root_.Finsupp.isSymmetric_matrixEquiv_symm (A : Fin r × Fin r →₀ ℕ) :
    ((matrixEquiv r r).symm A).val.IsSymmetric ↔ ∀ i j, A (i, j) = A (j, i) := by
  rw [Finsupp.val_matrixEquiv_symm_apply, ReverseSSYT.isSymmetric_merge, Subtype.val_inj,
    Matrix.reverseRSKMatrixEquiv_snd_fst_eq_snd_snd_iff, Matrix.IsSymm.ext_iff]
  simp [eq_comm]

/-- **A plane partition is symmetric if and only if its matrix is.** -/
theorem isSymmetric_iff_matrixEquiv (π : {π : PlanePartition // π.numRows ≤ r ∧ π.numCols ≤ r}) :
    π.val.IsSymmetric ↔ ∀ i j, matrixEquiv r r π (i, j) = matrixEquiv r r π (j, i) := by
  rw [← Finsupp.isSymmetric_matrixEquiv_symm, Equiv.symm_apply_apply]

end PlanePartition

end TauCeti
