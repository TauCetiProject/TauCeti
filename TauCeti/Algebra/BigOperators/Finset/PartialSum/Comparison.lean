/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Order.Fin.Basic

/-!
# Comparing all partial sums of two tuples

This file is about conditions on all partial sums `TauCeti.prefixSum k x` of a tuple `x`, or on
those of two tuples at once, such as the condition that all partial sums of `x` exceed those of `y`
by `0` or `1`.

## Main results

* `TauCeti.prefixSum_add_intCast`: adding an integer tuple adds its partial sums.
* `TauCeti.prefixSum_eq_zero_or_of_forall_le_one`: if the partial sums of an integer tuple and their
  differences lie between `-1` and `1`, the partial sums are all `0` or `1`, or all `0` or `-1`.
* `OrderEmbedding.forall_prefixSum_comp_iff`: a relation between all partial sums of two tuples can
  be checked after deleting coordinates at which both tuples vanish.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ}

/-- The partial sums of `x + d`, for an integer tuple `d`, are those of `x` plus those of `d`. -/
theorem prefixSum_add_intCast {R : Type*} [AddCommGroupWithOne R] (k : ℕ) (x : Fin n → R)
    (d : Fin n → ℤ) : prefixSum k (x + Int.cast ∘ d) = prefixSum k x + (prefixSum k d : ℤ) := by
  rw [prefixSum_add, Int.cast_prefixSum]
  rfl

/-- If the partial sums of an integer tuple and their differences lie between `-1` and `1`, the
partial sums are all `0` or `1`, or all `0` or `-1`. -/
theorem prefixSum_eq_zero_or_of_forall_le_one {d : Fin n → ℤ}
    (h₁ : ∀ j : Fin n, -1 ≤ prefixSum (j.val + 1) d ∧ prefixSum (j.val + 1) d ≤ 1)
    (h₂ : ∀ i j : Fin n, prefixSum (i.val + 1) d - prefixSum (j.val + 1) d ≤ 1) :
    (∀ k, prefixSum k d = 0 ∨ prefixSum k d = 1) ∨
      ∀ k, prefixSum k d = 0 ∨ prefixSum k d = -1 := by
  have hidx (k : ℕ) : prefixSum k d = 0 ∨ ∃ j : Fin n, prefixSum k d = prefixSum (j.val + 1) d := by
    obtain rfl | hk := k.eq_zero_or_pos
    · exact .inl (prefixSum_zero _)
    obtain hkn | hkn := le_or_gt k n
    · exact .inr ⟨⟨k - 1, by omega⟩, by congr 1; simp only; omega⟩
    obtain rfl | hn := n.eq_zero_or_pos
    · exact .inl (by simp [prefixSum_def])
    · refine .inr ⟨⟨n - 1, by omega⟩, ?_⟩
      rw [prefixSum_of_le hkn.le, prefixSum_of_le (by simp only; omega)]
  by_cases hpos : ∃ i : Fin n, prefixSum (i.val + 1) d = 1
  · obtain ⟨i, hi⟩ := hpos
    refine .inl fun k ↦ (hidx k).elim .inl fun ⟨j, hj⟩ ↦ ?_
    have := h₁ j
    have := h₂ i j
    omega
  · push Not at hpos
    refine .inr fun k ↦ (hidx k).elim .inl fun ⟨j, hj⟩ ↦ ?_
    have := h₁ j
    have := hpos j
    omega

/-- If two tuples vanish off the range of an increasing map `e`, a relation between all their
partial sums can be checked on the partial sums of their restrictions along `e`. -/
theorem _root_.OrderEmbedding.forall_prefixSum_comp_iff {M : Type*} [AddCommMonoid M] {m : ℕ}
    (e : Fin m ↪o Fin n) (r : M → M → Prop) {x y : Fin n → M} (hx : ∀ i ∉ Set.range e, x i = 0)
    (hy : ∀ i ∉ Set.range e, y i = 0) :
    (∀ k, r (prefixSum k (x ∘ e)) (prefixSum k (y ∘ e))) ↔
      ∀ k, r (prefixSum k x) (prefixSum k y) := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ by
    simpa only [e.prefixSum_comp k hx, e.prefixSum_comp k hy] using h _⟩
  -- The indices `i` with `e i < k` are those below some `l`.
  obtain ⟨l, hl⟩ := Fin.exists_forall_iff_val_lt (Q := fun i ↦ (e i).val < k)
    fun i j hij hj ↦ (Fin.le_def.1 (e.monotone hij)).trans_lt hj
  have key {z : Fin n → M} (hz : ∀ i ∉ Set.range e, z i = 0) :
      prefixSum k z = prefixSum l (z ∘ e) := by
    simp only [prefixSum_def, sum_filter]
    exact (Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ by simp [hz j hj])
      fun i ↦ by simp [hl]).symm
  rw [key hx, key hy]
  exact h l

end TauCeti
