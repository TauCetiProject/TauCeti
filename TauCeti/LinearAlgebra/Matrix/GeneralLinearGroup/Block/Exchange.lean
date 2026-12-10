/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Conjugation by the Siegel block exchange

Index the rows and columns of a matrix by `Fin (m + n)`, cut into a first block of `m` indices and
a last block of `n` indices, so that `Matrix.reindex finSumFinEquiv finSumFinEquiv` identifies the
block matrices `fromBlocks A B C D` with the matrices indexed by `Fin (m + n)`. Relabelling the rows
and the columns by the block exchange `finAddFlip` moves each block to the opposite corner,
`(A B; C D) ↦ (D C; B A)`, with no transpose or inversion of the blocks.

For `GL_(n + n)`, the permutation matrix of `finAddFlip` is the element of the Weyl group exchanging
the two Levi factors of the Siegel parabolic: conjugation by it sends `diag(a, d)` to `diag(d, a)`,
and it exchanges the unipotent radical of the Siegel parabolic, the matrices `(1 B; 0 1)`, with the
opposite one, the matrices `(1 0; C 1)`. It is an involution, so conjugating by it on either side
gives the same result. As a permutation it is the product of the longest element of `S_(n + n)`
and the longest element of `S_n × S_n` (`TauCeti.finSumPerm_revPerm_revPerm_mul_revPerm`), and it
is the longest minimal double coset representative for `S_n × S_n`
(`TauCeti.permCoxeterSystem_length_eq_mul_iff_of_isMinimalCosetRep_blockParabolicSet`).

## Main results

* `Matrix.reindex_fromBlocks_submatrix_finAddFlip_finAddFlip`: relabelling by the block exchange
  sends `(A B; C D)` to `(D C; B A)`.
* `TauCeti.permutationGL_finAddFlip_inv`: the permutation matrix of `finAddFlip` is an involution.
* `TauCeti.coe_permutationGL_finAddFlip_mul_mul`: conjugating by it relabels the rows and the
  columns by `finAddFlip`.
* `TauCeti.permutationGL_finAddFlip_mul_reindexGL_fromBlocksGL_mul`: conjugating by it sends
  `diag(a, d)` to `diag(d, a)`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.11 (the element `w₀^P` exchanging the two Levi blocks of the Siegel parabolic).
-/

public section

open Equiv Matrix

namespace Matrix

variable {R : Type*} {m n p q : ℕ}

/-- **The block exchange moves each block to the opposite corner.** Relabelling the rows and the
columns of `(A B; C D)`, indexed by `Fin (m + n)` and `Fin (p + q)`, by the block exchanges gives
`(D C; B A)`. -/
theorem reindex_fromBlocks_submatrix_finAddFlip_finAddFlip (A : Matrix (Fin m) (Fin p) R)
    (B : Matrix (Fin m) (Fin q) R) (C : Matrix (Fin n) (Fin p) R) (D : Matrix (Fin n) (Fin q) R) :
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D)).submatrix finAddFlip finAddFlip =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks D C B A) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

end Matrix

namespace TauCeti

variable {n : ℕ}

section Semiring

variable {R : Type*} [Semiring R]

/-- The permutation matrix of the Siegel block exchange is its own inverse. -/
@[simp]
theorem permutationGL_finAddFlip_inv :
    (permutationGL (k := R) (finAddFlip : Perm (Fin (n + n))))⁻¹ = permutationGL finAddFlip := by
  rw [← map_inv, finAddFlip_inv]

/-- Conjugating by the permutation matrix of the Siegel block exchange, which is its own inverse,
relabels the rows and the columns by `finAddFlip`. -/
theorem coe_permutationGL_finAddFlip_mul_mul (g : GL (Fin (n + n)) R) :
    ((permutationGL (k := R) (finAddFlip : Perm (Fin (n + n))) * g * permutationGL finAddFlip :
        GL (Fin (n + n)) R) : Matrix (Fin (n + n)) (Fin (n + n)) R) =
      (g : Matrix (Fin (n + n)) (Fin (n + n)) R).submatrix finAddFlip finAddFlip := by
  have h := permutationGL_mul_mul_inv (k := R) (finAddFlip : Perm (Fin (n + n))) g
  rw [permutationGL_finAddFlip_inv] at h
  rw [h, coe_reindexGL, finAddFlip_symm]

end Semiring

/-- **The Siegel block exchange exchanges the two Levi factors.** Conjugating the block diagonal
matrix `diag(a, d)` by the permutation matrix of `finAddFlip`, which is its own inverse, gives
`diag(d, a)`. -/
theorem permutationGL_finAddFlip_mul_reindexGL_fromBlocksGL_mul {R : Type*} [Ring R]
    (a d : GL (Fin n) R) :
    permutationGL (k := R) (finAddFlip : Perm (Fin (n + n))) *
        finSumFinEquiv.reindexGL R (fromBlocksGL (a, d)) * permutationGL finAddFlip =
      finSumFinEquiv.reindexGL R (fromBlocksGL (d, a)) := by
  ext : 1
  simp only [coe_permutationGL_finAddFlip_mul_mul, coe_reindexGL, coe_fromBlocksGL,
    ← reindex_apply, reindex_fromBlocks_submatrix_finAddFlip_finAddFlip]

end TauCeti
