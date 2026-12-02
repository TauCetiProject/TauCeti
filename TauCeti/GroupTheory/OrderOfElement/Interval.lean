/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Powers on integer intervals

A closed interval of integer exponents yields distinct powers of an element of finite
order precisely when the interval is shorter than one period.
-/

public section

namespace TauCeti

/-- Integer powers of a finite-order element are distinct on `[a, b]` if and only if
`b - a` is strictly smaller than its order. Empty intervals are included. -/
theorem zpow_injOn_Icc_iff {G : Type*} [Group G] {x : G} (hx : IsOfFinOrder x) (a b : ℤ) :
    (Set.Icc a b).InjOn (x ^ ·) ↔ b - a < (orderOf x : ℤ) := by
  have hpos : (0 : ℤ) < orderOf x := by exact_mod_cast hx.orderOf_pos
  constructor
  · intro hinj
    by_contra! h
    have hb : a + orderOf x ≤ b := by omega
    have heq : x ^ (a + orderOf x : ℤ) = x ^ a := by
      rw [zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
    have := hinj ⟨by omega, hb⟩ ⟨le_rfl, by omega⟩ heq
    omega
  · intro h i hi j hj hij
    rw [Set.mem_Icc] at hi hj
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (orderOf_dvd_sub_iff_zpow_eq_zpow.mpr hij)
      (by rw [abs_lt]; omega))

end TauCeti
