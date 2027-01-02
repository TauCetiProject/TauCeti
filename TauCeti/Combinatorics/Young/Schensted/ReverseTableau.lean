/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.ReverseTableau
public import TauCeti.Combinatorics.Young.Schensted.Matrix
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# The RSK correspondence with reverse tableaux

The `m × n` matrices of natural numbers correspond to the pairs `(P, Q)` of reverse semistandard
tableaux of a common shape, `P` with entries in `{0, …, n - 1}` and `Q` with entries in
`{0, …, m - 1}`. The matrix is turned by a half turn, `(i, j) ↦ (m - 1 - i, n - 1 - j)`, the
Robinson--Schensted--Knuth correspondence (`TauCeti.rskMatrixEquiv`) is applied, and the letters of
the two tableaux are complemented. The half turn undoes the effect of the complementation on the
multiplicities of the letters, so that again the entries of `P` are the column indices and those of
`Q` the row indices, with the multiplicities given by the matrix.

## Main definitions

* `TauCeti.reverseRSKMatrixEquiv`: the correspondence, as an equivalence.

## Main results

* `Matrix.sum_cells_snd_fst_reverseRSKMatrixEquiv`,
  `Matrix.sum_cells_snd_snd_reverseRSKMatrixEquiv`: the letters of the two tableaux are the column
  indices and the row indices, with multiplicity.
* `Matrix.card_fst_reverseRSKMatrixEquiv`, `Matrix.size_snd_fst_reverseRSKMatrixEquiv`,
  `Matrix.size_snd_snd_reverseRSKMatrixEquiv`: the number of cells of the shape and the sizes of the
  two tableaux.
* `Matrix.reverseRSKMatrixEquiv_transpose`: transposing the matrix exchanges the two tableaux.
* `Matrix.reverseRSKMatrixEquiv_snd_fst_eq_snd_snd_iff`: the two tableaux are equal if and only if
  the matrix is symmetric.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.20, pp. 368 and 370, where the correspondence is the reverse RSK algorithm `RSK'`,
  obtained by reading the two-line array from right to left and reversing the order of the letters
  in row insertion.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. The definition by a half turn and
  complementation is the description of the reverse algorithm in `rskReverse_eq_map_rsk_mapDomain`
  of `EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean`. The transposition and the
  symmetric case correspond to `rskReverse_transposeMat` and
  `transposeMat_eq_self_iff_rskReverse_fst_eq_snd` of the same file, and the sums over the cells to
  `sum_cells_entry_eq_sum_mul_of_tabContent_eq` of
  `EnumerativeCombinatorics/PlanePartition/RowColumnBound.lean`.
-/

public section

namespace TauCeti

/-- **The Robinson--Schensted--Knuth correspondence with reverse tableaux**: the `m × n` matrices of
natural numbers correspond to the pairs of reverse semistandard tableaux of a common shape, the
first in the alphabet `{0, …, n - 1}` of the column indices and the second in the alphabet
`{0, …, m - 1}` of the row indices. They are the complements of the two tableaux of the matrix
turned by a half turn. -/
noncomputable def reverseRSKMatrixEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℕ ≃
      Σ ν : YoungDiagram, BoundedReverseSSYT n ν × BoundedReverseSSYT m ν :=
  (Matrix.reindex Fin.revPerm Fin.revPerm).trans <| (rskMatrixEquiv m n).trans <|
    .sigmaCongrRight fun ν =>
      ((BoundedReverseSSYT.complEquiv n ν).prodCongr (BoundedReverseSSYT.complEquiv m ν)).symm

end TauCeti

namespace Matrix

open TauCeti

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)

/-- The two reverse tableaux of a matrix are the complements of the two semistandard tableaux of the
matrix turned by a half turn. -/
theorem reverseRSKMatrixEquiv_apply : reverseRSKMatrixEquiv m n A =
    ⟨(rskMatrixEquiv m n (A.submatrix Fin.rev Fin.rev)).1,
      (BoundedReverseSSYT.complEquiv n _).symm
        (rskMatrixEquiv m n (A.submatrix Fin.rev Fin.rev)).2.1,
      (BoundedReverseSSYT.complEquiv m _).symm
        (rskMatrixEquiv m n (A.submatrix Fin.rev Fin.rev)).2.2⟩ :=
  (rfl)

/-- Transposing a matrix exchanges its two reverse tableaux. -/
@[simp]
theorem reverseRSKMatrixEquiv_transpose : reverseRSKMatrixEquiv n m Aᵀ =
    ⟨(reverseRSKMatrixEquiv m n A).1, (reverseRSKMatrixEquiv m n A).2.2,
      (reverseRSKMatrixEquiv m n A).2.1⟩ := by
  rw [reverseRSKMatrixEquiv_apply Aᵀ, ← transpose_submatrix, rskMatrixEquiv_transpose,
    reverseRSKMatrixEquiv_apply]

/-- **The letters of the first reverse tableau** of a matrix are the column indices, the letter `j`
occurring as often as the sum of column `j`. This is stated as a formula for the sum of any function
of the entries. -/
theorem sum_cells_snd_fst_reverseRSKMatrixEquiv {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ c ∈ (reverseRSKMatrixEquiv m n A).1.cells,
        f ((reverseRSKMatrixEquiv m n A).2.1.val c.1 c.2) =
      ∑ j, (∑ i, A i j) • f j := by
  rw [reverseRSKMatrixEquiv_apply]
  dsimp only
  set x := rskMatrixEquiv m n (A.submatrix Fin.rev Fin.rev) with hx
  calc
    _ = ∑ c ∈ x.1.cells, f (n - 1 - x.2.1.val c.1 c.2) :=
      Finset.sum_congr rfl fun c hc => by
        rw [BoundedReverseSSYT.complEquiv_symm_apply_entry _ ((YoungDiagram.mem_cells c).1 hc)]
    _ = ∑ j : Fin n, x.2.1.val.content j • f (n - 1 - j) := by
      rw [← sum_card_filter_nsmul_eq_sum_comp (fun c hc => Finset.mem_range.2 <|
        x.2.1.entry_lt ((YoungDiagram.mem_cells c).1 hc)) fun k => f (n - 1 - k), Finset.sum_range]
      simp only [SemistandardYoungTableau.content_apply]
    _ = ∑ j, (∑ i, A i j) • f j := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx, content_snd_fst_rskMatrixEquiv, ← Equiv.sum_comp Fin.revPerm]
      simp [Fin.val_rev, (by omega : n - 1 - (n - (j + 1)) = j)]

/-- **The letters of the second reverse tableau** of a matrix are the row indices, the letter `i`
occurring as often as the sum of row `i`. This is stated as a formula for the sum of any function
of the entries. -/
theorem sum_cells_snd_snd_reverseRSKMatrixEquiv {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ c ∈ (reverseRSKMatrixEquiv m n A).1.cells,
        f ((reverseRSKMatrixEquiv m n A).2.2.val c.1 c.2) =
      ∑ i, (∑ j, A i j) • f i := by
  have h := sum_cells_snd_fst_reverseRSKMatrixEquiv Aᵀ f
  rw [reverseRSKMatrixEquiv_transpose] at h
  simpa only [transpose_apply] using h

/-- The number of cells of the common shape of the two reverse tableaux of a matrix is the sum of
its entries. -/
@[simp]
theorem card_fst_reverseRSKMatrixEquiv :
    (reverseRSKMatrixEquiv m n A).1.card = ∑ i, ∑ j, A i j := by
  simpa using sum_cells_snd_snd_reverseRSKMatrixEquiv A fun _ => (1 : ℕ)

/-- The size of the first reverse tableau of a matrix `A` is the sum of the column indices `j` of
the entries, each counted with multiplicity `A i j`. -/
@[simp]
theorem size_snd_fst_reverseRSKMatrixEquiv :
    (reverseRSKMatrixEquiv m n A).2.1.val.size = ∑ i, ∑ j, A i j * j := by
  rw [ReverseSSYT.size_eq_sum, sum_cells_snd_fst_reverseRSKMatrixEquiv A fun k => k,
    Finset.sum_comm]
  simp [Finset.sum_mul]

/-- The size of the second reverse tableau of a matrix `A` is the sum of the row indices `i` of the
entries, each counted with multiplicity `A i j`. -/
@[simp]
theorem size_snd_snd_reverseRSKMatrixEquiv :
    (reverseRSKMatrixEquiv m n A).2.2.val.size = ∑ i, ∑ j, A i j * i := by
  rw [ReverseSSYT.size_eq_sum, sum_cells_snd_snd_reverseRSKMatrixEquiv A fun k => k]
  simp [Finset.sum_mul]

/-- **Symmetric matrices**: the two reverse tableaux of a square matrix are equal if and only if the
matrix is symmetric. -/
@[simp]
theorem reverseRSKMatrixEquiv_snd_fst_eq_snd_snd_iff {A : Matrix (Fin n) (Fin n) ℕ} :
    (reverseRSKMatrixEquiv n n A).2.1 = (reverseRSKMatrixEquiv n n A).2.2 ↔ A.IsSymm := by
  rw [IsSymm, ← (reverseRSKMatrixEquiv n n).apply_eq_iff_eq, reverseRSKMatrixEquiv_transpose]
  simp [Sigma.ext_iff, Prod.ext_iff, eq_comm]

end Matrix
