/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.KnuthCorrespondence
public import TauCeti.Combinatorics.Young.Schensted.SemistandardRows
public import TauCeti.Combinatorics.Young.TwoLineArray
import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# The Robinson--Schensted--Knuth correspondence for matrices

The `m × n` matrices of natural numbers correspond to the pairs `(P, Q)` of semistandard tableaux of
a common shape, `P` with entries in `{0, …, n - 1}` and `Q` with entries in `{0, …, m - 1}`. The
matrix `A` is written as the two-line array in which the pair `(i, j)` occurs `A i j` times
(`TauCeti.twoLineArrayEquivMatrix`); `P` is the insertion tableau of its bottom letters, the column
indices, and `Q` records the top letters, the row indices (`TauCeti.robinsonSchenstedKnuth`).

## Main definitions

* `TauCeti.rskMatrixEquiv`: the correspondence, as an equivalence.

## Main results

* `Matrix.content_snd_fst_rskMatrixEquiv`, `Matrix.content_snd_snd_rskMatrixEquiv`: the contents of
  the two tableaux are the column sums and the row sums of the matrix.
* `Matrix.card_fst_rskMatrixEquiv`: the number of cells of the shape is the sum of the entries of
  the matrix.
* `Matrix.rskMatrixEquiv_transpose`: transposing the matrix exchanges the two tableaux.
* `Matrix.rskMatrixEquiv_snd_fst_eq_snd_snd_iff`: the two tableaux are equal if and only if the
  matrix is symmetric.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 4.1 and 4.2.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Sections 7.11 and 7.13.
-/

public section

open List

namespace TauCeti

variable {m n : ℕ}

/-- **The Robinson--Schensted--Knuth correspondence for matrices**: the `m × n` matrices of natural
numbers correspond to the pairs of semistandard tableaux of a common shape, the first in the
alphabet `{0, …, n - 1}` of the column indices and the second in the alphabet `{0, …, m - 1}` of the
row indices. The first is the insertion tableau and the second the recording tableau of the two-line
array of the matrix. -/
noncomputable def rskMatrixEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℕ ≃ Σ μ : YoungDiagram, BoundedSSYT n μ × BoundedSSYT m μ :=
  (twoLineArrayEquivMatrix.symm.trans robinsonSchenstedKnuthEquiv).trans
    (BoundedSSYT.pairRowsEquiv n m).symm

/-- The two-line array of the matrix of a pair of semistandard tableaux of a common shape has these
tableaux as its insertion tableau and its recording tableau. -/
@[simp]
theorem robinsonSchenstedKnuth_rskMatrixEquiv_symm_apply
    (x : Σ μ : YoungDiagram, BoundedSSYT n μ × BoundedSSYT m μ) :
    robinsonSchenstedKnuth (twoLineArrayEquivMatrix.symm ((rskMatrixEquiv m n).symm x)).val =
      (x.2.1.toRows, x.2.2.toRows) := by
  simp [rskMatrixEquiv, ← robinsonSchenstedKnuthEquiv_apply_coe]

end TauCeti

namespace Matrix

open TauCeti

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)

/-- The rows of the first tableau of a matrix are those of the insertion tableau of its two-line
array. -/
@[simp]
theorem toRows_snd_fst_rskMatrixEquiv : (rskMatrixEquiv m n A).2.1.toRows =
    (robinsonSchenstedKnuth (twoLineArrayEquivMatrix.symm A).val).1 := by
  simp [rskMatrixEquiv]

/-- The rows of the second tableau of a matrix are those of the recording tableau of its two-line
array. -/
@[simp]
theorem toRows_snd_snd_rskMatrixEquiv : (rskMatrixEquiv m n A).2.2.toRows =
    (robinsonSchenstedKnuth (twoLineArrayEquivMatrix.symm A).val).2 := by
  simp [rskMatrixEquiv]

/-- **The symmetry of the correspondence**: transposing a matrix exchanges its two tableaux. -/
@[simp]
theorem rskMatrixEquiv_transpose : rskMatrixEquiv n m Aᵀ =
    ⟨(rskMatrixEquiv m n A).1, (rskMatrixEquiv m n A).2.2, (rskMatrixEquiv m n A).2.1⟩ := by
  refine (BoundedSSYT.pairRowsEquiv m n).injective (Subtype.ext ?_)
  rw [BoundedSSYT.pairRowsEquiv_apply_coe, toRows_snd_fst_rskMatrixEquiv,
    toRows_snd_snd_rskMatrixEquiv, robinsonSchenstedKnuth_eq_swap_of_perm
    (twoLineArrayEquivMatrix.symm A).property (twoLineArrayEquivMatrix.symm Aᵀ).property]
  · simp
  · exact (perm_map_swap_iff_twoLineArrayEquivMatrix_eq_transpose _ _).mpr (by simp)

/-- The letter `j` occurs in the first tableau of a matrix as often as the sum of column `j`. -/
@[simp]
theorem content_snd_fst_rskMatrixEquiv (j : Fin n) :
    (rskMatrixEquiv m n A).2.1.val.content j = ∑ i, A i j := by
  rw [← BoundedSSYT.count_flatten_toRows, toRows_snd_fst_rskMatrixEquiv,
    (flatten_robinsonSchenstedKnuth_fst_perm _).count_eq,
    count_map_snd_eq_sum_twoLineArrayEquivMatrix, Equiv.apply_symm_apply]

/-- The letter `i` occurs in the second tableau of a matrix as often as the sum of row `i`. -/
@[simp]
theorem content_snd_snd_rskMatrixEquiv (i : Fin m) :
    (rskMatrixEquiv m n A).2.2.val.content i = ∑ j, A i j := by
  have h := content_snd_fst_rskMatrixEquiv Aᵀ i
  rw [rskMatrixEquiv_transpose] at h
  simpa only [transpose_apply] using h

/-- The number of cells of the common shape of the two tableaux of a matrix is the sum of its
entries. -/
@[simp]
theorem card_fst_rskMatrixEquiv : (rskMatrixEquiv m n A).1.card = ∑ i, ∑ j, A i j := by
  rw [← SemistandardYoungTableau.sum_content_eq_card
    fun _ h => (rskMatrixEquiv m n A).2.2.entry_lt h, Finset.sum_range]
  simp

/-- **Symmetric matrices**: the two tableaux of a square matrix are equal if and only if the matrix
is symmetric. -/
@[simp]
theorem rskMatrixEquiv_snd_fst_eq_snd_snd_iff {A : Matrix (Fin n) (Fin n) ℕ} :
    (rskMatrixEquiv n n A).2.1 = (rskMatrixEquiv n n A).2.2 ↔ A.IsSymm := by
  rw [IsSymm, ← (rskMatrixEquiv n n).apply_eq_iff_eq, rskMatrixEquiv_transpose]
  simp [Sigma.ext_iff, Prod.ext_iff, eq_comm]

end Matrix
