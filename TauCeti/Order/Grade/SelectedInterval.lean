/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
import TauCeti.Order.Grade

/-!
# Rank-selected intervals

Let `P` be a preorder graded by `ℕ`, and `S` a set of natural numbers. For `s ≤ t` in `P`, the
*rank-selected interval* `[s, t]_S` consists of `s`, `t` and the elements `u` of `[s, t]` whose rank
`grade ℕ u - grade ℕ s` above `s` belongs to `S`. If `s ≤ t` does not hold, then `[s, t]_S` is
empty, like `[s, t]`.

In a partial order the number `0` plays no role in `S`, since the only element of `[s, t]` of rank
`0` above `s` is `s` itself, which is selected in any case (`TauCeti.rankSelectedIcc_congr`).

## Main definitions

* `TauCeti.rankSelectedIcc s t S`: the rank-selected interval `[s, t]_S`.

## Main results

* `TauCeti.rankSelectedIcc_univ`, `TauCeti.rankSelectedIcc_empty`: selecting all ranks gives
  `[s, t]`, and selecting none gives `{s, t}` if `s ≤ t`.
* `TauCeti.rankSelectedIcc_congr`: in a partial order, `[s, t]_S` only depends on the nonzero
  elements of `S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.19.
* `TauCeti.rankSelectedIcc` is adapted from `EnumerativeCombinatorics.rankSelectedInterval` in
  `EnumerativeCombinatorics/Definitions.lean` of `AxiomMath/EnumerativeCombinatorics` (Colin
  Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

namespace TauCeti

section Preorder

variable {P : Type*} [Preorder P] [GradeOrder ℕ P]

/-- The *rank-selected interval* `[s, t]_S` of a preorder graded by `ℕ`: the elements `u` of
`[s, t]` which are `s`, or `t`, or whose rank `grade ℕ u - grade ℕ s` above `s` belongs to `S`. -/
def rankSelectedIcc (s t : P) (S : Set ℕ) : Set P :=
  {u ∈ Set.Icc s t | u = s ∨ u = t ∨ grade ℕ u - grade ℕ s ∈ S}

variable {s t u : P} {S : Set ℕ}

/-- The elements of the rank-selected interval `[s, t]_S`. -/
@[simp]
theorem mem_rankSelectedIcc :
    u ∈ rankSelectedIcc s t S ↔ (s ≤ u ∧ u ≤ t) ∧ (u = s ∨ u = t ∨ grade ℕ u - grade ℕ s ∈ S) :=
  Iff.rfl

/-- The lower end point `s` belongs to `[s, t]_S` exactly when `s ≤ t`. -/
theorem left_mem_rankSelectedIcc : s ∈ rankSelectedIcc s t S ↔ s ≤ t := by
  simp

/-- The upper end point `t` belongs to `[s, t]_S` exactly when `s ≤ t`. -/
theorem right_mem_rankSelectedIcc : t ∈ rankSelectedIcc s t S ↔ s ≤ t := by
  simp

/-- For `s ≤ u < t`, the element `u` belongs to `[s, t]_S` exactly when it is `s` or its rank above
`s` belongs to `S`. -/
theorem mem_rankSelectedIcc_of_le_of_lt (hsu : s ≤ u) (hut : u < t) :
    u ∈ rankSelectedIcc s t S ↔ u = s ∨ grade ℕ u - grade ℕ s ∈ S := by
  simp [hsu, hut.le, hut.ne]

/-- For `s < u < t`, the element `u` belongs to `[s, t]_S` exactly when its rank above `s` belongs
to `S`. -/
theorem mem_rankSelectedIcc_of_lt_of_lt (hsu : s < u) (hut : u < t) :
    u ∈ rankSelectedIcc s t S ↔ grade ℕ u - grade ℕ s ∈ S := by
  rw [mem_rankSelectedIcc_of_le_of_lt hsu.le hut, or_iff_right hsu.ne']

/-- If all ranks are selected, then `[s, t]_S` is the interval `[s, t]`. -/
@[simp]
theorem rankSelectedIcc_univ (s t : P) : rankSelectedIcc s t Set.univ = Set.Icc s t := by
  ext u
  simp

/-- If no rank is selected and `s ≤ t`, then `[s, t]_S` consists of `s` and `t`. -/
@[simp]
theorem rankSelectedIcc_empty (hst : s ≤ t) : rankSelectedIcc s t ∅ = {s, t} := by
  ext u
  simp only [mem_rankSelectedIcc, Set.mem_empty_iff_false, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff, and_iff_right_iff_imp]
  rintro (rfl | rfl)
  exacts [⟨le_rfl, hst⟩, ⟨hst, le_rfl⟩]

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]

/-- The rank-selected interval `[s, t]_S` only depends on the nonzero elements of `S`. -/
theorem rankSelectedIcc_congr {S T : Set ℕ} (h : ∀ n ≠ 0, n ∈ S ↔ n ∈ T) (s t : P) :
    rankSelectedIcc s t S = rankSelectedIcc s t T := by
  ext u
  simp only [mem_rankSelectedIcc]
  refine and_congr_right fun hu ↦ or_congr_right' fun hne ↦ or_congr_right ?_
  exact h _ (mt hu.1.grade_sub_grade_eq_zero_iff.1 (Ne.symm hne))

/-- Adding `0` to `S` does not change `[s, t]_S`. -/
@[simp]
theorem rankSelectedIcc_insert_zero (s t : P) (S : Set ℕ) :
    rankSelectedIcc s t (insert 0 S) = rankSelectedIcc s t S :=
  rankSelectedIcc_congr (fun n hn ↦ by simp [hn]) s t

/-- The rank-selected interval `[s, s]_S` consists of `s`. -/
@[simp]
theorem rankSelectedIcc_self (s : P) (S : Set ℕ) : rankSelectedIcc s s S = {s} := by
  ext u
  simp only [mem_rankSelectedIcc, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1.2.antisymm h.1.1, by rintro rfl; simp⟩

end PartialOrder

end TauCeti
