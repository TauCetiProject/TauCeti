/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeightedResolution.ValueSet

import Mathlib.Tactic.NormNum

/-!
# Examples of the invariant order and the value sets

* The invariant order puts a proper initial segment above the sequences it begins:
  `(1, 1, 1) < (1, 1, 2) < (1, 2, 1) < (1, 2) < (2, 2, 1)` and `(2, 2) < (2, 3) < (2) < (3, 3)`.
* `(5, 15/2) ∈ Γ₂`, since `(15/2)·4! = 180`; `(2, 3) ∈ Γ₂`; `(4, 4, 4) ∈ Γ₃`, with orders
  `(4, 24, 24·23!)`; and `(2, 1) ∈ Γ₂`, so `Γ_n` contains sequences that are not nondecreasing.
* The integrality condition is needed: `(1, 1/m) ∉ Γ₂` for `m ≥ 2`.
* The bound on the length is needed: the union of all `Γ_n` is not well-founded, as
  `(1) > (1, 1) > (1, 1, 1) > ⋯` shows.
-/

namespace TauCeti.WeightedResolution

open Invariant

example : ofList [1, 1, 1] < ofList [1, 1, 2] := by
  norm_num [ofList_cons_lt_ofList_cons_iff]
example : ofList [1, 1, 2] < ofList [1, 2, 1] := by
  norm_num [ofList_cons_lt_ofList_cons_iff]
example : ofList [1, 2, 1] < ofList [1, 2] := by
  norm_num [ofList_cons_lt_ofList_cons_iff]
example : ofList [1, 2] < ofList [2, 2, 1] := by
  norm_num [ofList_cons_lt_ofList_cons_iff]

example : ofList [2, 2] < ofList [2, 3] := by
  norm_num [ofList_cons_lt_ofList_cons_iff]
example : ofList [2, 3] < ofList [2] := by
  norm_num [ofList_cons_lt_ofList_cons_iff]
example : ofList [2] < ofList [3, 3] := by
  norm_num [ofList_cons_lt_ofList_cons_iff]

example : ofList [5, 15 / 2] ∈ valueSet 2 := by
  refine ofList_cons_mem_valueSet_succ_iff.mpr ⟨5, by norm_num, by norm_num, .inr ?_⟩
  rw [smul_ofList, valueSet_one]
  exact ⟨180, by norm_num, by simp [Nat.factorial]; norm_num⟩

example : ofList [2, 3] ∈ valueSet 2 := by
  refine ofList_cons_mem_valueSet_succ_iff.mpr ⟨2, by norm_num, by norm_num, .inr ?_⟩
  rw [smul_ofList, valueSet_one]
  exact ⟨3, by norm_num, by simp⟩

example : ofList [2, 1] ∈ valueSet 2 := by
  refine ofList_cons_mem_valueSet_succ_iff.mpr ⟨2, by norm_num, by norm_num, .inr ?_⟩
  rw [smul_ofList, valueSet_one]
  exact ⟨1, le_rfl, by simp⟩

example : ofList [4, 4, 4] ∈ valueSet 3 := by
  refine ofList_cons_mem_valueSet_succ_iff.mpr ⟨4, by norm_num, by norm_num, .inr ?_⟩
  rw [smul_ofList]
  refine ofList_cons_mem_valueSet_succ_iff.mpr ⟨24, by norm_num, by simp [Nat.factorial]; norm_num,
    .inr ?_⟩
  rw [smul_ofList, valueSet_one]
  exact ⟨24 * Nat.factorial 23, Nat.one_le_iff_ne_zero.mpr (by positivity),
    by simp [Nat.factorial_succ]; ring⟩

example {m : ℕ} (hm : 2 ≤ m) : ofList [1, 1 / m] ∉ valueSet 2 := by
  intro h
  obtain ⟨b, -, t, h, ht⟩ := mem_valueSet_succ.mp h
  simp only [ofList.injEq, List.cons.injEq] at h
  obtain ⟨hb, rfl⟩ := h
  obtain rfl : b = 1 := by exact_mod_cast hb.symm
  simp only [List.cons_ne_nil, false_or, smul_ofList, valueSet_one] at ht
  obtain ⟨c, hc, hc'⟩ := ht
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, List.map_cons,
    List.map_nil, ofList.injEq, List.cons.injEq, and_true] at hc'
  have hm' : (1 : ℚ) < m := by exact_mod_cast hm
  have : (1 : ℚ) / m < 1 := by rw [div_lt_one (by positivity)]; exact hm'
  have : (1 : ℚ) ≤ c := by exact_mod_cast hc
  linarith

example : ¬ (⋃ n, valueSet n).IsWF := by
  have hlt (k : ℕ) :
      ofList (List.replicate (k + 2) (1 : ℚ)) < ofList (List.replicate (k + 1) 1) := by
    induction k with
    | zero => exact ofList_cons_lt_ofList_singleton (List.cons_ne_nil _ _)
    | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ (n := k + 1)]
      exact ofList_cons_lt_ofList_cons_left_iff.mpr ih
  have hmem (k : ℕ) : ofList (List.replicate (k + 1) (1 : ℚ)) ∈ valueSet (k + 1) := by
    induction k with
    | zero => exact mem_valueSet_succ.mpr ⟨1, le_rfl, [], by simp, .inl rfl⟩
    | succ k ih =>
      refine mem_valueSet_succ.mpr
        ⟨1, le_rfl, List.replicate (k + 1) 1, by simp [List.replicate_succ], .inr ?_⟩
      simpa using ih
  rw [Set.isWF_iff_no_descending_seq]
  exact fun h => h (fun k => ofList (List.replicate (k + 1) 1)) (strictAnti_nat_of_succ_lt hlt)
    fun k => Set.mem_iUnion.mpr ⟨k + 1, hmem k⟩

end TauCeti.WeightedResolution
