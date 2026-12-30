/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Nonconsecutive
public import TauCeti.Combinatorics.Enumerative.Rook.HitNumber
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The ménage board and Touchard's formula

The *ménage board* of size `n` consists of the cells `(i, i)` and `(i, i + 1)`, with `i` modulo `n`.
The permutations whose graph avoids it are those counted by the ménage problem: once `n` women are
seated around a table with one free place between any two neighbours, they describe the ways to seat
their husbands in the free places so that nobody sits next to their partner.

For `n ≠ 1` the `2 * n` cells of the board can be listed around a circle as
`(0, 0), (0, 1), (1, 1), (1, 2), …, (n - 1, n - 1), (n - 1, 0)`, and two of them share a row or a
column exactly when they are neighbours on this circle. Hence the rook number `r_k` of the ménage
board is the number of ways to choose `k` of `2 * n` points on a circle with no two consecutive.
For `n ≥ 2` this number is `2 * n * (2 * n - k).choose k / (2 * n - k)`, by
`TauCeti.card_circularNonconsecutive_eq_div`. Expressing the hit numbers of a board through its rook
numbers then solves the ménage problem: this is Touchard's formula.

## Main definitions

* `TauCeti.menageBoard n`: the ménage board, as a set of cells of `Fin n × Fin n`.

## Main results

* `TauCeti.card_menageBoard`: for `n ≠ 1` the ménage board has `2 * n` cells.
* `TauCeti.rookNumber_menageBoard`: for `n ≠ 1` its rook numbers count the subsets of a circle of
  `2 * n` points without consecutive points.
* `TauCeti.hitPolynomial_menageBoard`: for `n ≠ 1` its hit polynomial is
  `∑_k #K(2n, k) (n - k)! (x - 1)^k`, with `K(2n, k)` the `k`-subsets of a circle of `2 * n` points
  without consecutive points.
* `TauCeti.hitNumber_menageBoard_zero`: Touchard's formula for the number of permutations avoiding
  the ménage board, for `n ≥ 2`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.3, Example 2.3.3 and Corollary 2.3.5.
* J. Touchard, *Sur un problème de permutations*, C. R. Acad. Sci. Paris 198 (1934), 631–633.
* C. Defant, AxiomProver, *EnumerativeCombinatorics*,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The definition `menageBoard` is adapted from
  `EnumerativeCombinatorics/Definitions.lean`; the listing of the cells and the proof of
  `rookNumber_menageBoard` are adapted from `menageSq`, `menageSq_injective`,
  `menageBoard_eq_map` and `rookNumber_menageBoard` in
  `EnumerativeCombinatorics/InclusionExclusion/Menage.lean`.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {n : ℕ}

/-- The ménage board of size `n`: the cells `(i, i)` and `(i, i + 1)` of `Fin n × Fin n`, where
`i + 1` is taken modulo `n`. -/
def menageBoard (n : ℕ) : Finset (Fin n × Fin n) :=
  {c | c.2 = c.1 ∨ c.2 = finRotate n c.1}

theorem menageBoard_def (n : ℕ) :
    menageBoard n = ({c | c.2 = c.1 ∨ c.2 = finRotate n c.1} : Finset (Fin n × Fin n)) := (rfl)

@[simp]
theorem mem_menageBoard {c : Fin n × Fin n} :
    c ∈ menageBoard n ↔ c.2 = c.1 ∨ c.2 = finRotate n c.1 := by
  rw [menageBoard_def, mem_filter_univ]

/-- The `j`-th cell of the ménage board, in the listing `(0, 0), (0, 1), (1, 1), (1, 2), …` around
a circle of `2 * n` points: its row is half of `j`, and its column is half of the successor of `j`
on the circle, both rounded down. -/
private def menageCell (j : Fin (2 * n)) : Fin n × Fin n :=
  (⟨j / 2, by omega⟩, ⟨finRotate (2 * n) j / 2, by omega⟩)

private theorem menageCell_injective (hn : n ≠ 1) : Function.Injective (menageCell (n := n)) := by
  intro a b h
  simp only [menageCell, Prod.mk.injEq, Fin.mk.injEq, Fin.coe_finRotate_eq_ite] at h
  grind

/-- Two different cells of the ménage board share a row or a column exactly when they are neighbours
in the listing around the circle. -/
private theorem menageCell_attack_iff {a b : Fin (2 * n)} (hab : a ≠ b) :
    (menageCell a).1 = (menageCell b).1 ∨ (menageCell a).2 = (menageCell b).2 ↔
      b = finRotate (2 * n) a ∨ a = finRotate (2 * n) b := by
  simp only [menageCell, Fin.ext_iff, Fin.coe_finRotate_eq_ite, ne_eq] at hab ⊢
  have := a.isLt
  have := b.isLt
  split_ifs <;> omega

private theorem menageBoard_eq_map (hn : n ≠ 1) :
    menageBoard n = univ.map ⟨menageCell, menageCell_injective hn⟩ := by
  ext ⟨i, j⟩
  simp only [mem_menageBoard, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, menageCell,
    Prod.mk.injEq, Fin.ext_iff, Fin.coe_finRotate_eq_ite]
  constructor
  · rintro (h | h)
    · exact ⟨⟨2 * i, by omega⟩, by grind⟩
    · exact ⟨⟨2 * i + 1, by omega⟩, by grind⟩
  · rintro ⟨a, h⟩
    grind

/-- For `n ≠ 1` the ménage board has `2 * n` cells. For `n = 1` the cells `(i, i)` and `(i, i + 1)`
coincide, and the board has one cell. -/
theorem card_menageBoard (hn : n ≠ 1) : #(menageBoard n) = 2 * n := by
  rw [menageBoard_eq_map hn, card_map, card_univ, Fintype.card_fin]

/-- For `n ≠ 1`, the number of ways to place `k` nonattacking rooks on the ménage board of size `n`
is the number of ways to choose `k` of `2 * n` points on a circle with no two consecutive. For
`n = 1` the board has one cell, so `r_1 = 1`, while there are `2` ways to choose one
of two points. -/
theorem rookNumber_menageBoard (hn : n ≠ 1) (k : ℕ) :
    (menageBoard n).rookNumber k = #(circularNonconsecutive (2 * n) k) := by
  have hne (i : Fin (2 * n)) : i ≠ finRotate (2 * n) i := by
    have h2 : 2 ≤ 2 * n := by have := i.pos; omega
    rw [ne_comm, ← Equiv.Perm.mem_supportFinset_iff, supportFinset_finRotate_of_le h2]
    exact mem_univ i
  rw [rookNumber_eq_card_filter, menageBoard_eq_map hn, powersetCard_map, filter_map, card_map]
  congr 1
  ext T
  simp only [mem_filter, mem_powersetCard_univ, mem_circularNonconsecutive, Function.comp_apply,
    RelEmbedding.coe_toEmbedding, mapEmbedding_apply, isNonattacking_iff, forall_mem_map,
    Function.Embedding.coeFn_mk, (menageCell_injective hn).ne_iff, ← not_or]
  refine and_congr_right fun _ ↦ ⟨fun h i hi hi' ↦ ?_, fun h a ha b hb hab hatt ↦ ?_⟩
  · exact h i hi _ hi' (hne i) ((menageCell_attack_iff (hne i)).2 (.inl rfl))
  · obtain rfl | rfl := (menageCell_attack_iff hab).1 hatt
    · exact h a ha hb
    · exact h b hb ha

/-- **Stanley, Corollary 2.3.5.** For `n ≠ 1`, the hit polynomial of the ménage board of size `n`
is `∑_k #K(2n, k) (n - k)! (x - 1)^k`, where `K(2n, k)` is the set of `k`-subsets of a circle of
`2 * n` points without consecutive points. -/
theorem hitPolynomial_menageBoard (R : Type*) [Ring R] (hn : n ≠ 1) :
    (menageBoard n).hitPolynomial R = ∑ k ∈ range (n + 1),
      ((#(circularNonconsecutive (2 * n) k) * (n - k).factorial : ℕ) : R[X]) * (X - 1) ^ k := by
  simp_rw [hitPolynomial_eq_sum_rookNumber_mul_factorial, Fintype.card_fin,
    rookNumber_menageBoard hn]

/-- **Touchard's formula** (Stanley, Corollary 2.3.5). For `n ≥ 2`, the number of permutations `w`
of `Fin n` with `w i ≠ i` and `w i ≠ i + 1` (modulo `n`) for every `i` is
`∑_k (-1)^k (2n / (2n - k)) C(2n - k, k) (n - k)!`; the division is exact.

For `n = 0` the sum vanishes while the empty permutation avoids the board, and for `n = 1` the sum
is `-1`. -/
theorem hitNumber_menageBoard_zero (hn : 2 ≤ n) :
    ((menageBoard n).hitNumber 0 : ℤ) = ∑ k ∈ range (n + 1),
      (-1) ^ k * ((2 * n * (2 * n - k).choose k / (2 * n - k) : ℕ) : ℤ) * (n - k).factorial := by
  rw [hitNumber_zero_eq_sum, Fintype.card_fin]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [rookNumber_menageBoard (by omega), card_circularNonconsecutive_eq_div (by omega)]

end TauCeti
