/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Vanishing of products of lists in monoids with zero

In a monoid with zero, a nonzero product of a list has no two neighbouring factors with product
zero. The product of a weakly increasing list vanishes when an entry whose square is zero occurs
at least twice.

## Main results

* `List.isChain_mul_ne_zero_of_prod_ne_zero`: neighbouring factors of a nonzero product of a list
  have nonzero product.
* `List.Pairwise.prod_map_eq_zero_of_two_le_count`: the product of a weakly increasing list with a
  repeated square-zero entry is zero.
-/

public section

namespace List

/-- If the product of a list in a monoid with zero is nonzero, then so is the product of any two
neighbouring factors. -/
theorem isChain_mul_ne_zero_of_prod_ne_zero {M : Type*} [MonoidWithZero M] {l : List M}
    (h : l.prod ≠ 0) : l.IsChain fun a b => a * b ≠ 0 := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton a
    | cons b l =>
      rw [prod_cons] at h
      refine isChain_cons_cons.2 ⟨fun hab => h ?_, ih (right_ne_zero_of_mul h)⟩
      rw [prod_cons, ← mul_assoc, hab, zero_mul]

variable {β : Type*} [PartialOrder β] [DecidableEq β]

/-- The product of a weakly increasing list vanishes when an entry whose square is zero occurs
twice. -/
theorem Pairwise.prod_map_eq_zero_of_two_le_count {R : Type*} [MonoidWithZero R]
    {l : List β} (hl : l.Pairwise (· ≤ ·)) (x : β → R) {i : β} (hi : x i * x i = 0)
    (hf : 2 ≤ l.count i) : (l.map x).prod = 0 := by
  induction l with
  | nil => simp at hf
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hai : a = i
    · subst a
      have hil : i ∈ l := List.count_pos_iff.1 (by
        have : 2 ≤ l.count i + 1 := by simpa using hf
        omega)
      obtain ⟨b, l, rfl⟩ := l.exists_cons_of_ne_nil (List.ne_nil_of_mem hil)
      have hib : i ≤ b := hl.1 b (by simp)
      have hbi : b ≤ i := by
        rcases List.mem_cons.1 hil with rfl | hil
        · exact le_rfl
        · exact (List.pairwise_cons.1 hl.2).1 i hil
      have hb : b = i := le_antisymm hbi hib
      subst b
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, hi, zero_mul]
    · have hf' : 2 ≤ l.count i := by
        simpa [List.count_cons, hai] using hf
      simp only [List.map_cons, List.prod_cons, ih hl.2 hf', mul_zero]

end List
