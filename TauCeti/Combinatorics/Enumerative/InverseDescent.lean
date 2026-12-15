/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.Combinatorics.Enumerative.Descent
import TauCeti.GroupTheory.Perm.LevelMatrix

/-!
# Permutations by the descents of the permutation and of its inverse

A composition `α = (a_0, …, a_(k-1))` of `n` cuts the positions `0, …, n - 1` into consecutive
blocks of sizes `a_0, …, a_(k-1)`. A word of length `n` is weakly increasing on every block of `α`
exactly when each of its descents is at the end of a block, that is, when `i + 1` is one of the
partial sums `a_0 + ⋯ + a_(j-1)` of `α` for every descent `i` of the word
(`Composition.forall_index_eq_imp_le_iff`).

Let `α` and `β` be compositions of `n`. The permutations `w` of `Fin n` such that every descent of
`w` is at the end of a block of `α` and every descent of `w⁻¹` is at the end of a block of `β` are
as many as the matrices of natural numbers with row sums the parts of `α` and column sums the parts
of `β` (`Composition.natCard_perm_descentSet_eq_card`). The bijection sends `w` to the matrix whose
entry at `(i, j)` is the number of positions in the block `i` of `α` that `w` sends into the block
`j` of `β`.

For instance, for `α = β = (1, …, 1)` there is no condition on `w`, and the matrices are the
permutation matrices; for `α = (n)` only the identity qualifies, and the only matrix is the row `β`.

## Main results

* `Composition.forall_index_eq_imp_le_iff`: a word is weakly increasing on the blocks of a
  composition exactly when its descents are at the ends of blocks, with the strict version
  `Composition.forall_index_eq_imp_lt_iff` for permutations.
* `Composition.natCard_perm_descentSet_eq_card`: the number of permutations with the descents of `w`
  and of `w⁻¹` at the ends of blocks of two compositions.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23.
-/

public section

open Finset TauCeti

namespace Composition

variable {n : ℕ} (α β : Composition n)

/-- **A word is weakly increasing on the blocks of a composition exactly when its descents are at
the ends of blocks**: `u a ≤ u b` for all positions `a < b` in a common block of `α` if and only if
`i + 1` is a partial sum of `α` for every descent `i` of `u`. -/
theorem forall_index_eq_imp_le_iff {L : Type*} [LinearOrder L] {u : Fin n → L} :
    (∀ ⦃a b⦄, a < b → α.index a = α.index b → u a ≤ u b) ↔
      ∀ i ∈ descentSet u, ∃ k, α.sizeUpTo k = i + 1 := by
  constructor
  · intro h i hi
    obtain ⟨hi', hlt⟩ := mem_descentSet.1 hi
    have hab : (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi'⟩ := Fin.lt_def.2 (Nat.lt_succ_self i)
    -- The positions `i` and `i + 1` lie in different blocks, so a block starts at `i + 1`.
    have hidx := (α.index_mono hab.le).lt_of_ne fun heq => (h hab heq).not_gt hlt
    exact α.mem_boundaries_iff.1 ((α.index_lt_index_iff_castSucc_mem_boundaries rfl).1 hidx)
  · intro h a b hab
    -- Induct on `b`: its predecessor `c` is `a` or lies after `a` in the same block.
    induction hm : (b : ℕ) using Nat.strong_induction_on generalizing b with
    | _ m ih =>
      intro heq
      obtain ⟨c, hc⟩ : ∃ c : Fin n, (b : ℕ) = c + 1 := ⟨⟨b - 1, by omega⟩, by simp; omega⟩
      have hac : a ≤ c := Fin.le_def.2 (by omega)
      have hcb : c ≤ b := Fin.le_def.2 (by omega)
      have hidx : α.index c = α.index b :=
        (α.index_mono hcb).antisymm (heq ▸ α.index_mono hac)
      have huc : u a ≤ u c := hac.eq_or_lt.elim (fun e => (congrArg u e).le) fun hac =>
        ih c (by omega) hac rfl (heq.trans hidx.symm)
      refine huc.trans (not_lt.1 fun hdesc => ?_)
      -- A descent at `c` would put a block boundary between `c` and `b`.
      refine ((α.index_lt_index_iff_castSucc_mem_boundaries hc).2
        (α.mem_boundaries_iff.2 ?_)).ne hidx
      simpa only [Fin.val_castSucc, hc] using h c ((mem_descentSet_iff_lt hc).2 hdesc)

/-- **A permutation is increasing on the blocks of a composition exactly when its descents are at
the ends of blocks.** -/
theorem forall_index_eq_imp_lt_iff {w : Equiv.Perm (Fin n)} :
    (∀ ⦃a b⦄, a < b → α.index a = α.index b → w a < w b) ↔
      ∀ i ∈ descentSet w, ∃ k, α.sizeUpTo k = i + 1 := by
  rw [← α.forall_index_eq_imp_le_iff]
  exact forall₃_congr fun a b hab => imp_congr_right fun _ =>
    (w.injective.ne hab.ne).le_iff_lt.symm

/-- **The number of permutations with prescribed descent positions for `w` and `w⁻¹`.** For
compositions `α` and `β` of `n`, the permutations `w` of `Fin n` such that `i + 1` is a partial sum
of `α` for every descent `i` of `w`, and a partial sum of `β` for every descent `i` of `w⁻¹`, are as
many as the matrices of natural numbers whose row sums are the parts of `α` (a row in the
antidiagonal `Finset.piAntidiag` of the part) and whose column sums are the parts of `β`. -/
theorem natCard_perm_descentSet_eq_card :
    Nat.card {w : Equiv.Perm (Fin n) // (∀ i ∈ descentSet w, ∃ k, α.sizeUpTo k = i + 1) ∧
        ∀ i ∈ descentSet ⇑w⁻¹, ∃ k, β.sizeUpTo k = i + 1} =
      #{A ∈ Fintype.piFinset fun i => piAntidiag univ (α.blocksFun i) |
        ∀ j, ∑ i, A i j = β.blocksFun j} := by
  simp only [← forall_index_eq_imp_lt_iff]
  rw [natCard_perm_lt_of_level_eq α.index_mono β.index_mono]
  simp only [card_filter_index_eq]

end Composition
