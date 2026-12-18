/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.Combinatorics.Enumerative.MarginMatrix
import TauCeti.GroupTheory.Perm.LevelMatrix

/-!
# Permutations by the descents of the permutation and of its inverse

A composition `α = (a_0, …, a_(k-1))` of `n` cuts the positions `0, …, n - 1` into consecutive
blocks of sizes `a_0, …, a_(k-1)`. A word of length `n` is weakly increasing on every block of `α`
exactly when each of its descents is at the end of a block, that is, when `i + 1` is one of the
partial sums `a_0 + ⋯ + a_(j-1)` of `α` for every descent `i` of the word
(`Composition.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le`). In terms of
compositions, the boundaries of the composition `Composition.ofDescentSet n D` of the descent set
`D` of the word are boundaries of `α`.

Let `α` and `β` be compositions of `n`. The permutations `w` of `Fin n` such that every descent of
`w` is at the end of a block of `α` and every descent of `w⁻¹` is at the end of a block of `β` are
as many as the matrices of natural numbers with row sums the parts of `α` and column sums the parts
of `β` (`Composition.natCard_perm_descentSet_subset_and_inv_subset_eq_card`). The bijection sends
`w` to the matrix whose entry at `(i, j)` is the number of positions in the block `i` of `α` that
`w` sends into the block `j` of `β`. It is `TauCeti.levelMatrixEquiv`; its inverse, from matrices to
permutations, is the classical construction of Stanley, *Enumerative Combinatorics*, Volume 2,
§7.11.

For instance, for `α = β = (1, …, 1)` there is no condition on `w`, and the matrices are the
permutation matrices; for `α = (n)` only the identity qualifies, and the only matrix is the row `β`.

## Main results

* `Composition.natCard_perm_descentSet_subset_and_inv_subset_eq_card`: the number of permutations
  `w` with the descents of `w`, and those of `w⁻¹`, among the ends of blocks of two compositions.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.11 (matrices and permutations) and §7.23
  (the count by descents).
-/

public section

open Finset TauCeti

namespace Composition

variable {n : ℕ} (α β : Composition n)

/-- **The number of permutations whose descents, and whose inverse's descents, lie at allowed
positions.** For compositions `α` and `β` of `n`, the permutations `w` of `Fin n` such that the
descent set of `w` is contained in the positions allowed by `α`, and that of `w⁻¹` in those allowed
by `β`, are as many as the matrices of natural numbers whose row sums are the parts of `α` and whose
column sums are the parts of `β`. The positions allowed by `α` are the `i` with `i + 1` a partial
sum of `α`; the containment is stated as the inclusion of the boundaries of the composition of the
descent set in the boundaries of `α`. Not every allowed position has to be a descent. -/
theorem natCard_perm_descentSet_subset_and_inv_subset_eq_card :
    Nat.card {w : Equiv.Perm (Fin n) //
        (ofDescentSet n (descentSet w)).boundaries ⊆ α.boundaries ∧
          (ofDescentSet n (descentSet ⇑w⁻¹)).boundaries ⊆ β.boundaries} =
      #(marginMatrices α.blocksFun β.blocksFun) := by
  simp only [ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_lt, Equiv.injective]
  rw [natCard_perm_and_inv_strictMonoOn_levels_eq_card α.index_mono β.index_mono]
  simp only [card_filter_index_eq]

end Composition
