/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Injectivity of powers on a powered finite family

Raising a finite family to a common multiple of the orders of its finite-order quotients
gives a range on which every positive power map is injective.

In a commutative group with zero, all positive power maps are injective on a set exactly when no
quotient of two distinct elements of the set has finite order.
-/

public section

namespace TauCeti

open Finset

/-- For a finite family in a commutative group, some positive power of the family has a range
on which every positive power map is injective. -/
theorem exists_pos_injOn_pow_range_pow {G ι : Type*} [CommGroup G] [Finite ι] (α : ι → G) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → Set.InjOn (fun x : G ↦ x ^ n) (Set.range (α · ^ d)) := by
  classical
  let _ := Fintype.ofFinite ι
  let orders (p : ι × ι) := max 1 (orderOf (α p.1 / α p.2))
  let d := univ.lcm orders
  have hd : 0 < d := Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun p _ ↦ by
    exact Nat.ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨d, hd, ?_⟩
  rintro n hn _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ heq
  have hpow : (α i / α j) ^ (d * n) = 1 := by
    rw [pow_mul, div_pow, div_pow, div_eq_one]
    exact heq
  have horder : 0 < orderOf (α i / α j) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨d * n, mul_pos hd hn, hpow⟩).orderOf_pos
  have hdvd : orderOf (α i / α j) ∣ d := by
    simpa only [orders, max_eq_right (Nat.one_le_iff_ne_zero.mpr horder.ne')] using
      (Finset.dvd_lcm (f := orders) (mem_univ (i, j)))
  have h := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rwa [div_pow, div_eq_one] at h

/-- In a commutative group with zero, every positive power map is injective on a set `S` exactly
when no quotient of distinct elements of `S` has finite order. The set may contain zero. -/
theorem forall_injOn_pow_iff_pairwise_not_isOfFinOrder_div {G₀ : Type*} [CommGroupWithZero G₀]
    (S : Set G₀) :
    (∀ n : ℕ, 0 < n → Set.InjOn (fun x : G₀ ↦ x ^ n) S) ↔
      S.Pairwise fun x y ↦ ¬IsOfFinOrder (x / y) := by
  simp only [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro h x hx y hy hne ⟨n, hn, hpow⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [hn.ne'] at hpow
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero n hy0)] at hpow
    exact hne (h n hn hx hy hpow)
  · intro h n hn x hx y hy (hxy : x ^ n = y ^ n)
    by_contra hne
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne', pow_eq_zero_iff hn.ne'] at hxy
      exact hne hxy
    exact h hx hy hne ⟨n, hn, by rw [div_pow, hxy, div_self (pow_ne_zero n hy0)]⟩

end TauCeti
