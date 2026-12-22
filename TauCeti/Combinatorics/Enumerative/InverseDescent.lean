/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.Combinatorics.Enumerative.MarginMatrix
import Mathlib.Data.Fintype.Perm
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

Requiring the descents to be exactly the ends of the blocks, that is, `w` to have descent
composition `α` and `w⁻¹` descent composition `β`, gives a finer count. By inclusion and exclusion
over the compositions coarser than `α` and `β`, it is the alternating sum of the coarse counts
(`Composition.natCast_natCard_perm_descentSet_eq_and_inv_eq`). The signs are the Möbius function
of the refinement order (`Composition.sum_neg_one_pow_length_sub_length_right`).

## Main results

* `Composition.natCard_perm_descentSet_subset_and_inv_subset_eq_card`: the number of permutations
  `w` with the descents of `w`, and those of `w⁻¹`, among the ends of blocks of two compositions.
* `Composition.natCast_natCard_perm_descentSet_eq_and_inv_eq`: the number of permutations `w` such
  that `w` has descent composition `α` and `w⁻¹` has descent composition `β`, as an alternating
  sum of the numbers above.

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

/-- **Permutations by the descent compositions of the permutation and of its inverse, by inclusion
and exclusion.** For compositions `α` and `β` of `n`, the number of permutations `w` of `Fin n`
such that `w` has descent composition `α` and `w⁻¹` has descent composition `β` is, in any ring,
the alternating sum `∑_(γ, δ) (-1)^(ℓ(α) - ℓ(γ)) (-1)^(ℓ(β) - ℓ(δ)) N(γ, δ)` over the
compositions `γ` coarser than `α` and `δ` coarser than `β`. Here `N(γ, δ)` is the number of
permutations `w` whose descents are among the positions allowed by `γ`, and those of `w⁻¹` among
the positions allowed by `δ`, as in
`Composition.natCard_perm_descentSet_subset_and_inv_subset_eq_card`. -/
theorem natCast_natCard_perm_descentSet_eq_and_inv_eq {R : Type*} [Ring R] :
    (Nat.card {w : Equiv.Perm (Fin n) //
        ofDescentSet n (descentSet w) = α ∧ ofDescentSet n (descentSet ⇑w⁻¹) = β} : R) =
      ∑ γ : Composition n with γ.boundaries ⊆ α.boundaries,
        ∑ δ : Composition n with δ.boundaries ⊆ β.boundaries,
          (-1 : R) ^ (α.length - γ.length) * (-1) ^ (β.length - δ.length) *
            Nat.card {w : Equiv.Perm (Fin n) //
              (ofDescentSet n (descentSet w)).boundaries ⊆ γ.boundaries ∧
                (ofDescentSet n (descentSet ⇑w⁻¹)).boundaries ⊆ δ.boundaries} := by
  classical
  -- For a composition `θ`, the signed sum over the `γ` coarser than `α` with `θ` finer than `γ`
  -- detects `θ = α`.
  have key (θ α : Composition n) :
      ∑ γ : Composition n with γ.boundaries ⊆ α.boundaries,
        (if θ.boundaries ⊆ γ.boundaries then (-1 : R) ^ (α.length - γ.length) else 0) =
          if θ = α then 1 else 0 := by
    rw [← sum_neg_one_pow_length_sub_length_right θ α, ← sum_filter, filter_filter]
    exact sum_congr (filter_congr fun _ _ => and_comm) fun _ _ => rfl
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, natCast_card_filter]
  calc _ = ∑ w : Equiv.Perm (Fin n),
        (∑ γ : Composition n with γ.boundaries ⊆ α.boundaries,
          if (ofDescentSet n (descentSet w)).boundaries ⊆ γ.boundaries then
            (-1 : R) ^ (α.length - γ.length) else 0) *
        (∑ δ : Composition n with δ.boundaries ⊆ β.boundaries,
          if (ofDescentSet n (descentSet ⇑w⁻¹)).boundaries ⊆ δ.boundaries then
            (-1 : R) ^ (β.length - δ.length) else 0) := by
        simp only [key, ite_zero_mul_ite_zero, mul_one]
    _ = _ := by
        -- Expand the product and move the sum over `w` inside the sums over `γ` and `δ`.
        simp only [sum_mul_sum]
        refine sum_comm.trans (sum_congr rfl fun γ _ => sum_comm.trans
          (sum_congr rfl fun δ _ => ?_))
        rw [mul_sum]
        exact sum_congr rfl fun w _ => by rw [ite_zero_mul_ite_zero, mul_ite_zero, mul_one]

end Composition
