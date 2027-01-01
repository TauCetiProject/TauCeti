/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Bounds on natural casts and reciprocals in ordered fields

A nonzero natural number whose reciprocal, cast into a preordered division semiring, is less than
one is at least two. This converts the reciprocal-sum hypothesis for a hyperbolic triangle group
into the parameter bounds needed for its trigonometric matrix representation. Conversely, every
natural number other than one has reciprocal less than one in a linearly ordered division semiring
(`Nat.cast_inv_lt_one`).

A natural number `b < M`, cast into a linearly ordered field, satisfies
`b / M ≤ 1 - 1 / M`. A natural number `j ≤ K`, cast into a linearly ordered semifield, satisfies
`j / K ∈ [0, 1]` (`Nat.cast_div_mem_Icc`), and for `j < K` also `(j + 1) / K ∈ [0, 1]`
(`Nat.cast_add_one_div_mem_Icc`).

The field quotient `m / n` of natural numbers, in a linearly ordered semifield, exceeds the cast of
the natural quotient `m / n` by less than one (`Nat.cast_div_cast_lt_cast_div_add_one`), the
strict companion of Mathlib's `Nat.cast_div_le`.
-/

public section

namespace TauCeti

/-- A nonzero natural number whose reciprocal is less than one is at least two. -/
theorem two_le_of_cast_inv_lt_one {α : Type*} [DivisionSemiring α] [Preorder α]
    {p : ℕ} (hp : p ≠ 0) (h : (p : α)⁻¹ < 1) : 2 ≤ p := by
  refine (Nat.two_le_iff p).2 ⟨hp, ?_⟩
  rintro rfl
  simp at h

end TauCeti

namespace Nat

/-- A natural number other than one has reciprocal less than one in a linearly ordered division
semiring. For zero the reciprocal is zero. -/
lemma cast_inv_lt_one {α : Type*} [DivisionSemiring α] [LinearOrder α] [IsStrictOrderedRing α]
    {n : ℕ} (h : n ≠ 1) : (n : α)⁻¹ < 1 := by
  rcases h.lt_or_gt with h | h
  · simp [Nat.lt_one_iff.mp h]
  · exact inv_lt_one_of_one_lt₀ (one_lt_cast.mpr h)

/-- A natural number `b` below `M` satisfies `b / M ≤ 1 - 1 / M` in a linearly ordered field. -/
lemma cast_div_le_one_sub_inv {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {b M : ℕ} (hb : b < M) : (b : α) / M ≤ 1 - 1 / M := by
  rw [le_sub_iff_add_le, ← add_div, div_le_one (by exact_mod_cast (Nat.zero_le _).trans_lt hb)]
  exact_mod_cast hb

/-- A natural number `j` at most `K` satisfies `j / K ∈ [0, 1]` in a linearly ordered semifield. -/
lemma cast_div_mem_Icc {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {j K : ℕ} (h : j ≤ K) : (j : α) / K ∈ Set.Icc 0 1 :=
  ⟨div_nonneg j.cast_nonneg K.cast_nonneg, div_le_one_of_le₀ (by exact_mod_cast h) K.cast_nonneg⟩

/-- A natural number `j` below `K` satisfies `(j + 1) / K ∈ [0, 1]` in a linearly ordered
semifield. -/
lemma cast_add_one_div_mem_Icc {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {j K : ℕ} (h : j < K) : ((j : α) + 1) / K ∈ Set.Icc 0 1 := by
  exact_mod_cast cast_div_mem_Icc (α := α) (succ_le_of_lt h)

/-- For `k < n`, the point `(k + 1)/(n + 1)` lies strictly between `k/n` and `(k + 1)/n`. -/
lemma cast_add_one_div_add_one_mem_Ioo {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {k n : ℕ} (hk : k < n) :
    ((k : α) + 1) / (n + 1) ∈ Set.Ioo ((k : α) / n) ((k + 1) / n) := by
  have hn : (0 : α) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt hk)
  have hk' : (k : α) < n := Nat.cast_lt.2 hk
  refine ⟨?_, div_lt_div_of_pos_left (add_pos_of_nonneg_of_pos k.cast_nonneg zero_lt_one)
    hn (lt_add_one _)⟩
  rw [div_lt_div_iff₀ hn (hn.trans (lt_add_one _)), mul_add, add_mul, mul_one, one_mul]
  exact add_lt_add_right hk' _

/-- The field quotient `m / n` of natural numbers is less than the cast of their natural quotient
plus one, in a linearly ordered semifield. This is the strict companion of `Nat.cast_div_le`. -/
lemma cast_div_cast_lt_cast_div_add_one {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] (m n : ℕ) : (m : α) / n < ((m / n : ℕ) : α) + 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [div_lt_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast (add_one_mul (m / n) n).symm ▸ lt_div_mul_add hn

end Nat
