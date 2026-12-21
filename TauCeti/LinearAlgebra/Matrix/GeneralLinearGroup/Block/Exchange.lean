/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.BlockSum
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Conjugation by the Siegel block exchange

Index the rows and columns of a matrix by `Fin (n + n)`, cut into two blocks of `n` indices. For
`GL_(n + n)`, the permutation matrix of the block exchange `finAddFlip` is the element of the Weyl
group exchanging the two Levi factors of the Siegel parabolic: conjugation by it sends the block
sum `diag(a, d)` to `diag(d, a)`. Relabelling the rows and the columns of any block matrix
`(A B; C D)` by `finAddFlip` gives `(D C; B A)`, with no transpose or inversion of the blocks
(`Matrix.reindex_fromBlocks_submatrix_finAddFlip_finAddFlip`), so conjugation also exchanges the
unipotent radical of the Siegel parabolic, the matrices `(1 B; 0 1)`, with the opposite one, the
matrices `(1 0; C 1)`. The permutation matrix of `finAddFlip` is an involution, so conjugating by
it on either side gives the same result.

As a permutation, `finAddFlip` is the product of the longest element of `S_(n + n)` and the
longest element of `S_n × S_n` (`TauCeti.finSumPerm_revPerm_revPerm_mul_revPerm`). It is the
unique longest `(n, n)`-shuffle
(`TauCeti.permCoxeterSystem_length_eq_mul_iff_of_isMinimalCosetRep_blockParabolicSet`), and its
inverse is a shuffle too (`TauCeti.isMinimalCosetRep_blockParabolicSet_finAddFlip_inv`), so it is
the longest minimal double coset representative for `S_n × S_n`.

## Main results

* `TauCeti.permutationGL_finAddFlip_inv`: the permutation matrix of `finAddFlip` is an involution.
* `TauCeti.permutationGL_finAddFlip_mul_blockSumGL_mul`: conjugating by it sends `diag(a, d)` to
  `diag(d, a)`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.11 (the element `w₀^P` exchanging the two Levi blocks of the Siegel parabolic).
-/

public section

open Equiv Matrix

namespace TauCeti

variable {n : ℕ}

/-- The permutation matrix of the Siegel block exchange is its own inverse. -/
@[simp]
theorem permutationGL_finAddFlip_inv {R : Type*} [Semiring R] :
    (permutationGL (k := R) (finAddFlip : Perm (Fin (n + n))))⁻¹ = permutationGL finAddFlip := by
  rw [← map_inv, finAddFlip_inv]

/-- **The Siegel block exchange exchanges the two Levi factors.** Conjugating the block sum
`diag(a, d)` by the permutation matrix of `finAddFlip`, which is its own inverse, gives
`diag(d, a)`. This is the case of equal blocks of `TauCeti.permutationGL_mul_blockSumGL_mul_inv`. -/
theorem permutationGL_finAddFlip_mul_blockSumGL_mul {R : Type*} [Ring R] (a d : GL (Fin n) R) :
    permutationGL (k := R) (finAddFlip : Perm (Fin (n + n))) * blockSumGL R (a, d) *
        permutationGL finAddFlip =
      blockSumGL R (d, a) := by
  simpa [Equiv.reindexGL_refl] using permutationGL_mul_blockSumGL_mul_inv (a, d)

end TauCeti
