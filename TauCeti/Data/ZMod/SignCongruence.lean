/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Data.ZMod.Units

/-!
# Descent of sign congruences at dyadic levels

Modulo `2^(n+j+2)`, a unit whose `r`-th power is a sign already reduces to a sign modulo
`2^(n+2)` if the `2`-part of `r` is at most `2^j`. We use Mathlib's complementary subgroups
`ZMod.isComplement'_zpowers_unitFive_neg_one` to separate the sign and the power of `5`.
-/

public section

namespace ZMod

/-- If the `r`-th power of a dyadic unit is a sign and `2^(j+1)` does not divide `r`,
then the unit is a sign after reducing the level by `j` steps. -/
theorem unitsMap_eq_one_or_eq_neg_one_of_pow {n j r : ℕ}
    (u : (ZMod (2 ^ (n + j + 2)))ˣ) (hr : ¬ 2 ^ (j + 1) ∣ r)
    (hu : u ^ r = 1 ∨ u ^ r = -1) :
    let h : 2 ^ (n + 2) ∣ 2 ^ (n + j + 2) := pow_dvd_pow 2 (by omega)
    unitsMap h u = 1 ∨ unitsMap h u = -1 := by
  intro h
  let v : (ZMod (2 ^ (n + j + 2)))ˣ := unitFive
  let S := Subgroup.zpowers (-1 : (ZMod (2 ^ (n + j + 2)))ˣ)
  have hc : (Subgroup.zpowers v).IsComplement' S :=
    isComplement'_zpowers_unitFive_neg_one _
  obtain ⟨⟨a, b⟩, rfl⟩ := hc.2 u
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp a.property)
  have hak : (a : (ZMod (2 ^ (n + j + 2)))ˣ) = v ^ k := hk.symm
  have hpow : (a : (ZMod (2 ^ (n + j + 2)))ˣ) ^ r = 1 := by
    have hb : (b : (ZMod (2 ^ (n + j + 2)))ˣ) ^ r ∈ S := S.pow_mem b.property r
    have hab := Subgroup.mem_zpowers_neg_one_iff.mpr hu
    rw [mul_pow] at hab
    exact (Subgroup.disjoint_def.mp hc.disjoint)
      ((Subgroup.zpowers v).pow_mem a.property r) ((S.mul_mem_cancel_right hb).mp hab)
  have hv : orderOf v = 2 ^ (n + j) := by simp [v, orderOf_unitFive]
  have ho : orderOf (a : (ZMod (2 ^ (n + j + 2)))ˣ) ∣ 2 ^ (n + j) := by
    rw [hak, ← hv]
    exact orderOf_pow_dvd k
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ho
  have hlj : l ≤ j := by
    by_contra! hlt
    exact hr ((pow_dvd_pow 2 hlt).trans (hl.symm ▸ orderOf_dvd_of_pow_eq_one hpow))
  have hk' : 2 ^ n ∣ k := by
    have hh := (pow_dvd_pow 2 hlj : 2 ^ l ∣ 2 ^ j)
    have he := (orderOf_dvd_iff_pow_eq_one.mp (hl.symm ▸ hh) :
      (a : (ZMod (2 ^ (n + j + 2)))ˣ) ^ (2 ^ j : ℕ) = 1)
    rw [hak, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hv, pow_add] at he
    exact Nat.dvd_of_mul_dvd_mul_right (by positivity) he
  have ha : unitsMap h (a : (ZMod (2 ^ (n + j + 2)))ˣ) = 1 := by
    rw [hak, map_pow, unitsMap_unitFive, ← orderOf_dvd_iff_pow_eq_one, orderOf_unitFive]
    simpa using hk'
  rw [map_mul, ha, one_mul]
  rcases Subgroup.mem_zpowers_neg_one_iff.mp b.property with hb | hb <;>
    simp [hb, unitsMap_neg]

end ZMod
