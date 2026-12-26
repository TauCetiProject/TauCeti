/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.CuspTruncationSet.PTypicalIndex
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Checks for the cusp counting function

For `(a,b) = (2,3)`: `ℓ(2,3,12) = 1`, from `(i,j) = (3,2)` alone, and `ℓ(2,3,6) = 0`, since
the only representations `6 = 2·3 + 3·0 = 2·0 + 3·2` each have a zero coefficient. The set
`S(2,3,1) = {1,…,10} ∪ {12}` has `11` elements and its coprime part `T(2,3,1) = {1,5,7}` has `3`.
For `(a,b) = (2,5)`, `T(2,5,0) = {1,3}` has `2` elements.

For the `p`-typical lengths: `{1,2,3,4}` has `2`-typical lengths `3` at `1` and `1` at `3`, which
add up to `4`; at `3` the set `{1,2,3}` has `2`-typical length `1` and `{1,2}` has `0`. For the cusp
`(a,b) = (2,3)`, `r = 0` and `p = 2`, the set `S(2,3,0) = {1,2,3,4,6}` has length `3` at `1`, while
the index `h(2,3,0,2,1) = min 3 1` is `1`, the number of elements of `T(2,3,0) = {1}`.
-/

open TauCeti BigWitt

example : cuspCount 2 3 12 = 1 := by
  simpa using cuspCount_mul_left (a := 2) (b := 3) (by decide) (by decide) (by decide) 6

example : cuspCount 2 3 6 = 0 := by
  simpa using cuspCount_mul_mul (a := 2) (b := 3) (by decide) (by decide) (by decide) 1

example : (cuspTruncationSet 2 3 1 : Set ℕ).ncard = 11 := by
  have := ncard_cuspTruncationSet (a := 2) (b := 3) (by decide) (by decide) (by decide) 1
  omega

example : (cuspCoprimeSet 2 3 1 : Set ℕ).ncard = 3 := by
  have := ncard_cuspCoprimeSet (a := 2) (b := 3) (by decide) (by decide) (by decide) 1
  omega

example : (cuspCoprimeSet 2 5 0 : Set ℕ).ncard = 2 := by
  have := ncard_cuspCoprimeSet (a := 2) (b := 5) (by decide) (by decide) (by decide) 0
  omega

example : (TruncationSet.Ioc 4).pTypicalLength 2 1 = 3 := by
  rw [TruncationSet.pTypicalLength_Ioc_eq_add_one_iff] <;> decide

example : (TruncationSet.Ioc 4).pTypicalLength 2 3 = 1 := by
  rw [TruncationSet.pTypicalLength_Ioc_eq_add_one_iff] <;> decide

example : (TruncationSet.Ioc 3).pTypicalLength 2 3 = 1 := by
  rw [TruncationSet.pTypicalLength_Ioc_eq_add_one_iff] <;> decide

example : (TruncationSet.Ioc 2).pTypicalLength 2 3 = 0 := by
  simp

example : cuspPTypicalIndex 2 3 0 2 1 = 1 := by
  have hS : (cuspTruncationSet 2 3 0).pTypicalLength 2 1 = 3 := by
    rw [pTypicalLength_cuspTruncationSet_eq_add_one_iff two_ne_zero, ← not_lt,
      cuspCount_pos_iff two_pos three_pos, cuspCount_pos_iff two_pos three_pos]
    exact ⟨by norm_num, by norm_num, AddSubmonoid.subset_closure (by simp)⟩
  have h2 : (2 : ℕ).factorization 2 = 1 := by simp [Nat.prime_two.factorization]
  rw [cuspPTypicalIndex_of_dvd_left (by decide) (by simp [h2]), hS, h2]
  rfl
