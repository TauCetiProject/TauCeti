/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Operations

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.GroupTheory.OrderOfElement

/-!
# Injectivity of powers on a powered finite family

Raising a finite family to a common multiple of the orders of its finite-order quotients
gives a range on which every positive power map is injective.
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

end TauCeti
