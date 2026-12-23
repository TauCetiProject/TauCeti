/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Combinatorics.SetFamily.FranklWilson
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Sum

/-!
# Examples of the Frankl–Wilson inequalities

These examples exercise the nonuniform Frankl–Wilson inequality
`Finset.card_le_sum_choose_of_isIntersectingOf`, the theorem of Alon, Babai and Suzuki
`Finset.card_le_sum_choose_of_card_mem`, the modular inequality
`Finset.card_le_sum_choose_of_natCast_card_notMem` and the forbidden-intersection bound
`Finset.card_le_sum_choose_of_inter_ne`.

* The extremal families are the families `TauCeti.Examples.FranklWilson.subsetsCardMem K` of all
  subsets of the ground set whose size lies in `K`. They have `∑ k ∈ K, C(n, k)` members
  (`TauCeti.Examples.FranklWilson.card_subsetsCardMem`), and when every size in `K` is at most `s`
  two distinct members meet in fewer than `s` elements
  (`TauCeti.Examples.FranklWilson.isIntersectingOf_range_subsetsCardMem`).
* For `r ≤ s + 1`, the subsets whose sizes lie among the `r` values from `s + 1 - r` to `s`
  attain the bound `C(n, s) + ⋯ + C(n, s + 1 - r)` of Alon, Babai and Suzuki, with
  `L = {0, …, s - 1}` (`TauCeti.Examples.FranklWilson.card_le_sum_choose_of_card_mem_sharp`; a
  larger `r` gives the same family as `r = s + 1`). For `r = s + 1` these
  are the subsets with at most `s` elements, which attain the nonuniform Frankl–Wilson bound
  `C(n, 0) + ⋯ + C(n, s)`
  (`TauCeti.Examples.FranklWilson.card_le_sum_choose_of_isIntersectingOf_sharp`).
* With `L = ∅` the nonuniform bound says that a family has at most one member, and for `s ≥ n` it
  is the number `2 ^ n` of all subsets. When the sizes may be anything from `0` to `n` and `s ≤ n`,
  the hypothesis of Alon, Babai and Suzuki holds and their bound is the nonuniform one.
* The hypothesis `#L < k + #K` cannot be dropped: on a four-element set, the six two-element
  subsets meet pairwise in `0` or `1` elements, so they are `{0, 1, 5, 6}`-intersecting, while
  the bound would be `C(4, 4) = 1`.
* For `p = 2` and `L = {0}` the modular inequality bounds a family with odd sizes and even
  pairwise intersections by `n + 1`. The uniform form of the modular inequality, with bound
  `C(n, #L)` for a family of `k`-element sets (Alon–Babai–Suzuki Theorem 1.2 as printed), fails
  under the hypotheses of `Finset.card_le_sum_choose_of_natCast_card_notMem` alone: for `p = 5`
  and `L = {0, 2, 3}`, the three one-element subsets of a three-element set satisfy them, are
  uniform of size `k = 1` with `n = 3 < #L + k = 4`, and `3 > C(3, 3) = 1`.
* For the forbidden-intersection bound with `p = 2`, the four three-element subsets of a
  four-element set satisfy its hypotheses, as they meet pairwise in two elements, and
  `4 ≤ 1 + 4`; with `p = 3`, the twenty-one five-element subsets of a seven-element set satisfy
  them, as they meet pairwise in at least three elements, and `21 ≤ 1 + 7 + 21`.

## References

* N. Alon, L. Babai and H. Suzuki, *Multilinear polynomials and Frankl–Ray-Chaudhuri–Wilson type
  intersection theorems*, J. Combin. Theory Ser. A 58 (1991), 165–180, Theorems 1.2–1.4 and 3.1.
* J. Matoušek, *Thirty-three Miniatures*, Student Mathematical Library 53, AMS (2010),
  Miniature 17.
-/

public section

open Finset

namespace TauCeti.Examples.FranklWilson

variable {α : Type*} [Fintype α]

/-! ### The subsets with prescribed sizes -/

variable (α) in
/-- The family of all subsets of the finite type `α` whose size lies in `K`. -/
def subsetsCardMem (K : Finset ℕ) : Finset (Finset α) := {A | #A ∈ K}

@[simp]
theorem mem_subsetsCardMem {K : Finset ℕ} {A : Finset α} : A ∈ subsetsCardMem α K ↔ #A ∈ K := by
  simp [subsetsCardMem]

/-- There are `∑ k ∈ K, C(n, k)` subsets of an `n`-element set whose size lies in `K`. -/
@[simp]
theorem card_subsetsCardMem (K : Finset ℕ) :
    #(subsetsCardMem α K) = ∑ k ∈ K, (Fintype.card α).choose k := by
  rw [card_eq_sum_card_fiberwise (f := card) fun A hA ↦ mem_subsetsCardMem.mp hA]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext A
  simp only [mem_filter, mem_subsetsCardMem, mem_powersetCard_univ]
  exact ⟨And.right, fun h ↦ ⟨h ▸ hk, h⟩⟩

variable [DecidableEq α]

/-- If every size in `K` is at most `s`, two distinct subsets with sizes in `K` meet in fewer than
`s` elements. -/
theorem isIntersectingOf_range_subsetsCardMem {K : Finset ℕ} {s : ℕ} (hK : ∀ k ∈ K, k ≤ s) :
    Set.IsIntersectingOf (range s : Set ℕ) (subsetsCardMem α K : Set (Finset α)) := by
  intro A hA B hB hAB
  have hAs := hK _ (mem_subsetsCardMem.mp hA)
  have hBs := hK _ (mem_subsetsCardMem.mp hB)
  rw [coe_range, Set.mem_Iio]
  by_contra! hle
  have hA' : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hB' : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (hBs.trans hle)
  exact hAB (hA'.symm.trans hB')

/-! ### The bounds of Alon–Babai–Suzuki and of Frankl–Wilson are attained -/

/-- **The theorem of Alon, Babai and Suzuki is sharp.** The subsets of an `n`-element set whose
sizes lie in `K = {s + 1 - r, …, s}` meet pairwise in a number of elements in
`L = {0, …, s - 1}`, the sizes in `K` satisfy `#L < k + #K`, and the family has exactly
`C(n, s + 1 - r) + ⋯ + C(n, s)` members, the bound of `Finset.card_le_sum_choose_of_card_mem`.
For `r ≥ s + 1` the family consists of all subsets with at most `s` elements. -/
theorem card_le_sum_choose_of_card_mem_sharp (r s : ℕ) :
    (∀ A ∈ subsetsCardMem α (Ico (s + 1 - r) (s + 1)), #A ∈ Ico (s + 1 - r) (s + 1)) ∧
      (∀ k ∈ Ico (s + 1 - r) (s + 1), #(range s) < k + #(Ico (s + 1 - r) (s + 1))) ∧
      Set.IsIntersectingOf (range s : Set ℕ)
        (subsetsCardMem α (Ico (s + 1 - r) (s + 1)) : Set (Finset α)) ∧
      #(subsetsCardMem α (Ico (s + 1 - r) (s + 1))) =
        ∑ j ∈ Ico (#(range s) + 1 - #(Ico (s + 1 - r) (s + 1))) (#(range s) + 1),
          (Fintype.card α).choose j := by
  have hK : #(Ico (s + 1 - r) (s + 1)) = s + 1 - (s + 1 - r) := Nat.card_Ico _ _
  refine ⟨fun A hA ↦ mem_subsetsCardMem.mp hA, fun k hk ↦ ?_,
    isIntersectingOf_range_subsetsCardMem fun k hk ↦ Nat.lt_succ_iff.mp (mem_Ico.mp hk).2, ?_⟩
  · rw [card_range, hK]
    have := (mem_Ico.mp hk).1
    omega
  · rw [card_subsetsCardMem, card_range, hK, Nat.sub_sub_self (Nat.sub_le _ _)]

/-- **The nonuniform Frankl–Wilson inequality is sharp.** The subsets of an `n`-element set with at
most `s` elements meet pairwise in a number of elements in `L = {0, …, s - 1}`, and there are
`C(n, 0) + ⋯ + C(n, s)` of them, the bound of `Finset.card_le_sum_choose_of_isIntersectingOf`. -/
theorem card_le_sum_choose_of_isIntersectingOf_sharp (s : ℕ) :
    Set.IsIntersectingOf (range s : Set ℕ) (subsetsCardMem α (range (s + 1)) : Set (Finset α)) ∧
      #(subsetsCardMem α (range (s + 1))) =
        ∑ i ∈ range (#(range s) + 1), (Fintype.card α).choose i := by
  have h := (card_le_sum_choose_of_card_mem_sharp (α := α) (s + 1) s).2.2
  simpa only [Nat.sub_self, Nat.Ico_zero_eq_range, card_range] using h

/-! ### Degenerate cases of the nonuniform inequality -/

-- With `L = ∅` no pair of distinct members satisfies the intersection condition, so the family
-- has at most `C(n, 0) = 1` member.
example (F : Finset (Finset α)) (h : Set.IsIntersectingOf (∅ : Set ℕ) (F : Set (Finset α))) :
    #F ≤ 1 := by
  simpa using F.card_le_sum_choose_of_isIntersectingOf ∅ (by simpa using h)

-- For `s ≥ n` the bound `C(n, 0) + ⋯ + C(n, s)` is the number `2 ^ n` of all subsets.
example {s : ℕ} (hs : Fintype.card α ≤ s) :
    ∑ i ∈ range (s + 1), (Fintype.card α).choose i = 2 ^ Fintype.card α := by
  rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hs), Nat.sum_range_choose, add_eq_left]
  exact sum_eq_zero fun i hi ↦ Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (mem_Ico.mp hi).1)

-- When the sizes may be anything from `0` to `n` and `s ≤ n`, every subset has a size in
-- `K = {0, …, n}`, the hypothesis `#L < k + #K` of Alon, Babai and Suzuki holds, and their bound
-- is the nonuniform Frankl–Wilson bound.
example (L : Finset ℕ) (hL : #L ≤ Fintype.card α) :
    (∀ A : Finset α, #A ∈ range (Fintype.card α + 1)) ∧
      (∀ k ∈ range (Fintype.card α + 1), #L < k + #(range (Fintype.card α + 1))) ∧
      ∑ j ∈ Ico (#L + 1 - #(range (Fintype.card α + 1))) (#L + 1), (Fintype.card α).choose j =
        ∑ i ∈ range (#L + 1), (Fintype.card α).choose i := by
  refine ⟨fun A ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_univ A)),
    fun k _ ↦ by rw [card_range]; omega, ?_⟩
  rw [card_range, Nat.sub_eq_zero_of_le (by omega), Nat.Ico_zero_eq_range]

/-! ### The hypothesis of Alon, Babai and Suzuki cannot be dropped -/

-- On a four-element set, the six two-element subsets meet pairwise in `0` or `1` elements, so
-- they form a `{0, 1, 5, 6}`-intersecting family with all sizes in `K = {2}`.
example : Set.IsIntersectingOf ({0, 1, 5, 6} : Set ℕ)
      (subsetsCardMem (Fin 4) {2} : Set (Finset (Fin 4))) ∧
    #(subsetsCardMem (Fin 4) {2}) = 6 := by
  refine ⟨(isIntersectingOf_range_subsetsCardMem (s := 2) (by simp)).mono ?_, ?_⟩
  · intro x hx
    simp only [coe_range, Set.mem_Iio] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · simp only [card_subsetsCardMem, sum_singleton, Fintype.card_fin]
    decide

-- Here `s = 4` and `r = 1`, the size `k = 2` is not larger than `s - r = 3`, and the bound of
-- Alon, Babai and Suzuki would be `C(4, 4) = 1 < 6`.
example : ¬#({0, 1, 5, 6} : Finset ℕ) < 2 + #({2} : Finset ℕ) ∧
    ∑ j ∈ Ico (#({0, 1, 5, 6} : Finset ℕ) + 1 - #({2} : Finset ℕ))
      (#({0, 1, 5, 6} : Finset ℕ) + 1), (4 : ℕ).choose j = 1 := by
  decide

/-! ### The modular inequality -/

-- For `p = 2` and `L = {0}`, a family with members of odd size and even pairwise intersections
-- has at most `n + 1` members.
example (F : Finset (Finset α)) (hsize : ∀ A ∈ F, Odd #A)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Even #(A ∩ B)) :
    #F ≤ Fintype.card α + 1 := by
  have h := F.card_le_sum_choose_of_natCast_card_notMem ({0} : Finset (ZMod 2))
    (fun A hA ↦ by simpa [ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd] using hsize A hA)
    (fun A hA B hB hAB ↦ by
      simpa [ZMod.natCast_eq_zero_iff_even] using hinter A hA B hB hAB)
  simpa [sum_range_succ, add_comm] using h

-- For `p = 5` and `L = {0, 2, 3}`, the three one-element subsets of a three-element set have size
-- `1 ∉ L` and pairwise intersections of size `0 ∈ L`. So the modular inequality applies, with the
-- bound `1 + 3 + 3 + 1 = 8`. The uniform modular bound `C(n, #L)` for a `k`-uniform family, here
-- `C(3, 3) = 1`, fails, because `n = 3 < #L + k = 4`.
example :
    (∀ A ∈ subsetsCardMem (Fin 3) {1}, ((#A : ℕ) : ZMod 5) ∉ ({0, 2, 3} : Finset (ZMod 5))) ∧
      (∀ A ∈ subsetsCardMem (Fin 3) {1}, ∀ B ∈ subsetsCardMem (Fin 3) {1}, A ≠ B →
        ((#(A ∩ B) : ℕ) : ZMod 5) ∈ ({0, 2, 3} : Finset (ZMod 5))) ∧
      #(subsetsCardMem (Fin 3) {1}) = 3 ∧
      ∑ i ∈ range (#({0, 2, 3} : Finset (ZMod 5)) + 1), (3 : ℕ).choose i = 8 ∧
      (3 : ℕ).choose #({0, 2, 3} : Finset (ZMod 5)) = 1 := by
  decide

/-! ### The forbidden-intersection bound -/

/-- Two `(2p - 1)`-element subsets of a set of at most `3p - 2` elements meet in at least
`p` elements, so never in exactly `p - 1`. -/
private theorem card_inter_ne_of_card_eq {p : ℕ} (hp : 1 ≤ p) (hn : Fintype.card α ≤ 3 * p - 2)
    {A B : Finset α} (hA : #A = 2 * p - 1) (hB : #B = 2 * p - 1) : #(A ∩ B) ≠ p - 1 := by
  have h := card_union_add_card_inter A B
  have hU := card_le_univ (A ∪ B)
  omega

-- For `p = 2`, the four three-element subsets of a four-element set have size `2p - 1 = 3` and
-- meet pairwise in two elements, never in `p - 1 = 1`, so the forbidden-intersection bound
-- `1 + 4 = 5` applies to them.
example :
    (∀ A ∈ subsetsCardMem (Fin 4) {3}, #A = 2 * 2 - 1) ∧
      (∀ A ∈ subsetsCardMem (Fin 4) {3}, ∀ B ∈ subsetsCardMem (Fin 4) {3}, A ≠ B →
        #(A ∩ B) ≠ 2 - 1) ∧
      #(subsetsCardMem (Fin 4) {3}) = 4 ∧
      ∑ i ∈ range 2, (Fintype.card (Fin 4)).choose i = 5 := by
  refine ⟨fun A hA ↦ by simpa using hA, fun A hA B hB _ ↦ card_inter_ne_of_card_eq (p := 2)
    (by norm_num) (by simp) (by simpa using hA) (by simpa using hB), ?_, ?_⟩ <;>
  simp only [card_subsetsCardMem, sum_singleton, Fintype.card_fin] <;> decide

-- For `p = 3`, the twenty-one five-element subsets of a seven-element set have size
-- `2p - 1 = 5` and meet pairwise in at least three elements, never in `p - 1 = 2`, so the
-- forbidden-intersection bound `1 + 7 + 21 = 29` applies to them.
example :
    (∀ A ∈ subsetsCardMem (Fin 7) {5}, #A = 2 * 3 - 1) ∧
      (∀ A ∈ subsetsCardMem (Fin 7) {5}, ∀ B ∈ subsetsCardMem (Fin 7) {5}, A ≠ B →
        #(A ∩ B) ≠ 3 - 1) ∧
      #(subsetsCardMem (Fin 7) {5}) = 21 ∧
      ∑ i ∈ range 3, (Fintype.card (Fin 7)).choose i = 29 := by
  refine ⟨fun A hA ↦ by simpa using hA, fun A hA B hB _ ↦ card_inter_ne_of_card_eq (p := 3)
    (by norm_num) (by simp) (by simpa using hA) (by simpa using hB), ?_, ?_⟩ <;>
  simp only [card_subsetsCardMem, sum_singleton, Fintype.card_fin] <;> decide

end TauCeti.Examples.FranklWilson
