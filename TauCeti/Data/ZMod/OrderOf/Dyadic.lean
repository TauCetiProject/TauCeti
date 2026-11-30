/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Multiplicity

/-!
# Dyadic lower bounds for multiplicative orders

Lifting the exponent bounds the order of a signed odd residue: if the residue is neither
`1` nor `-1` modulo `2 ^ e`, its order at a sufficiently deep dyadic level is a multiple
of `2 ^ e`. This is useful for certifying long orbits from short congruence tests.
-/

public section

namespace ZMod

/-- If `2 ^ e` divides neither `a - 1` nor `a + 1`, the order of `-a` modulo `2 ^ n`
is a multiple of `2 ^ e` when `2 * e ≤ n`. For a nonunit residue the order is zero. -/
theorem two_pow_dvd_orderOf_neg_natCast_of_not_dvd {a e n : ℕ}
    (hminus : ¬ 2 ^ e ∣ a - 1) (hplus : ¬ 2 ^ e ∣ a + 1) (hn : 2 * e ≤ n) :
    2 ^ e ∣ orderOf (-(a : ZMod (2 ^ n))) := by
  by_cases hu : ¬ IsUnit (-(a : ZMod (2 ^ n)))
  · rw [orderOf_eq_zero_iff.mpr fun hf ↦ hu hf.isUnit]
    exact dvd_zero _
  have hu := not_not.mp hu
  let r := orderOf (-(a : ZMod (2 ^ n)))
  have he : e ≠ 0 := by rintro rfl; exact hplus (by simp)
  have ha : Odd a := Nat.coprime_two_right.mp
    (((ZMod.isUnit_iff_coprime a _).mp (by simpa using hu.neg)).coprime_dvd_right
      (dvd_pow_self _ (by omega : n ≠ 0)))
  have ha₁ : 1 < a := by
    have ha₀ := ha.pos
    by_contra! h
    have : a = 1 := by omega
    exact hminus (by simp [this])
  have hr : r ≠ 0 := (orderOf_pos_iff.mpr hu.isOfFinOrder).ne'
  have hre : (a : ZMod (2 ^ n)) ^ (2 * r) = 1 := by
    rw [← (show Even (2 * r) from even_two.mul_right r).neg_pow, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have hpow : 1 < a ^ (2 * r) := Nat.one_lt_pow (by omega) ha₁
  have hd : 2 ^ n ∣ a ^ (2 * r) - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hpow.le, Nat.cast_pow, Nat.cast_one, hre, sub_self]
  have hval := Nat.multiplicity_pow_two_sub_one ha₁ ha.not_two_dvd_nat (by omega : 2 * r ≠ 0)
    (even_two.mul_right r)
  rw [Nat.multiplicity_mul (by decide : 2 ≠ 0) hr,
    Nat.multiplicity_self (by decide : 1 < 2)] at hval
  have h₁ (k : ℕ) := Nat.pow_dvd_iff_le_multiplicity (k := k)
    (by decide : 2 ≠ 1) (by omega : a - 1 ≠ 0)
  have h₂ (k : ℕ) := Nat.pow_dvd_iff_le_multiplicity (k := k)
    (by decide : 2 ≠ 1) (by omega : a + 1 ≠ 0)
  have hmax : multiplicity 2 (a - 1) + multiplicity 2 (a + 1) ≤ e := by
    have hleft := Nat.lt_of_not_ge (mt (h₁ e).mpr hminus)
    have hright := Nat.lt_of_not_ge (mt (h₂ e).mpr hplus)
    have hmod : a % 4 = 1 ∨ a % 4 = 3 := by
      obtain ⟨k, hk⟩ := ha
      omega
    rcases hmod with h | h
    · have hh : ¬ 2 ^ 2 ∣ a + 1 := by norm_num; omega
      have := Nat.lt_of_not_ge (mt (h₂ 2).mpr hh)
      omega
    · have hh : ¬ 2 ^ 2 ∣ a - 1 := by norm_num; omega
      have := Nat.lt_of_not_ge (mt (h₁ 2).mpr hh)
      omega
  have hlow := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (by omega)).mp hd
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hr).mpr (by omega)

end ZMod
