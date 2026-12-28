/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Defs

/-!
# Products of lists in monoids with zero

In a monoid with zero, a nonzero product of a list has no two neighbouring factors with product
zero (`List.isChain_mul_ne_zero_of_prod_ne_zero`). The product of a weakly increasing list
vanishes when an entry whose square is zero occurs at least twice
(`List.Pairwise.prod_map_eq_zero_of_two_le_count`).

Give each pair `(a, b)` of consecutive entries of a list the value `1` if `r a b`, for a relation
`r`, and `0` otherwise. The product of these values is `1` if the list is a chain for `r`, and `0`
otherwise (`List.prod_zipWith_boole_tail`).

If each mapped factor fixes a right factor `z` when its entry satisfies a predicate and kills
it otherwise, the ordered product fixes `z` when all entries satisfy the predicate and kills
it otherwise (`List.prod_map_mul_eq_ite`).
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

/-- Give each pair `(a, b)` of consecutive entries of a list the value `1` if `r a b`, and `0`
otherwise. The product of these values is `1` if the list is a chain for `r`, and `0` otherwise. -/
theorem prod_zipWith_boole_tail {α R : Type*} [MulZeroOneClass R] (r : α → α → Prop)
    [DecidableRel r] (l : List α) :
    (l.zipWith (fun a b => if r a b then (1 : R) else 0) l.tail).prod =
      if l.IsChain r then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.tail_cons] at ih ⊢
      rw [List.zipWith_cons_cons, List.prod_cons, ih, ite_zero_mul_ite_zero, one_mul]
      exact if_congr List.isChain_cons_cons.symm rfl rfl

/-- If each mapped factor either fixes or kills a right factor according to a predicate,
the ordered product acts as the identity when every list entry satisfies the predicate
and as zero otherwise. -/
theorem prod_map_mul_eq_ite {ι M : Type*} [MonoidWithZero M] (rs : List ι)
    (f : ι → M) (z : M) (P : ι → Prop) [DecidablePred P]
    (hf : ∀ r ∈ rs, f r * z = if P r then z else 0) :
    (rs.map f).prod * z = if ∀ r ∈ rs, P r then z else 0 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [map_cons, prod_cons, mul_assoc, ih fun s hs ↦ hf s (mem_cons_of_mem _ hs)]
    by_cases h : ∀ s ∈ rs, P s <;> by_cases hr : P r <;> simp [h, hr, hf r mem_cons_self]

end List
