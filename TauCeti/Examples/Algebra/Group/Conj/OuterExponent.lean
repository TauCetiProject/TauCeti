/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Group.Conj.OuterExponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Outer exponents of small groups

The outer exponents of the cyclic groups of orders `2`, `4` and `6` and of the quaternion group,
computed from the definition.

* For `C₂` the units modulo the exponent `2` are trivial, so the outer exponent is `1`.
* For `C₄` inversion moves the generator, and `3 ≡ 1 [MOD 2]`, so no proper divisor of the exponent
  `4` is a modulus.
* For `C₆` the units modulo `6` are `1` and `5`, which are already distinct modulo `3`: the outer
  exponent `3` is a proper divisor of the exponent `6`, and is not `1`.
* The quaternion group `Q₈` also has exponent `4`, but each of its elements is conjugate to its
  inverse, so its outer exponent is `1`. The outer exponent depends on the conjugacy classes, not
  only on the element orders.
-/

open Monoid

-- `C₂`: the exponent divides `2`.
example : outerExponent (Multiplicative (ZMod 2)) = 1 :=
  outerExponent_eq_one_of_exponent_dvd_two (by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card])

-- `C₄`: the outer exponent is the exponent `4`, since `g ^ 3 ≠ g` for a generator `g`.
example : outerExponent (Multiplicative (ZMod 4)) = 4 := by
  have exponent_multiplicative_zmod : exponent (Multiplicative (ZMod 4)) = 4 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  have hd := outerExponent_dvd_exponent (Multiplicative (ZMod 4))
  rw [exponent_multiplicative_zmod] at hd
  have h2 : ¬ outerExponent (Multiplicative (ZMod 4)) ∣ 2 := by
    rw [outerExponent_dvd_iff, isConjPowModulus_iff_pow_eq_pow, exponent_multiplicative_zmod]
    intro h
    exact absurd (h (a := 3) (b := 1) (by decide) (by decide) (by decide)
      (Multiplicative.ofAdd 1)) (by decide)
  have hle := Nat.le_of_dvd (by norm_num) hd
  interval_cases outerExponent (Multiplicative (ZMod 4)) <;> simp_all

-- `C₆`: the outer exponent `3` is neither `1` nor the exponent `6`.
example : outerExponent (Multiplicative (ZMod 6)) = 3 := by
  have exponent_multiplicative_zmod : exponent (Multiplicative (ZMod 6)) = 6 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  have h3 : outerExponent (Multiplicative (ZMod 6)) ∣ 3 := by
    rw [outerExponent_dvd_iff, isConjPowModulus_iff_pow_eq_pow, exponent_multiplicative_zmod]
    intro a b ha hb hab g
    -- Numbers prime to `6` are odd, so congruence modulo `3` gives congruence modulo `6`.
    have h2 : a ≡ b [MOD 2] := by
      have ha2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (ha.coprime_dvd_right (by norm_num)))
      have hb2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hb.coprime_dvd_right (by norm_num)))
      exact ha2.trans hb2.symm
    have h6 : a ≡ b [MOD 6] := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp ⟨h2, hab⟩
    rw [← exponent_multiplicative_zmod] at h6
    exact pow_eq_pow_of_modEq h6 (pow_exponent_eq_one g)
  have h1 : outerExponent (Multiplicative (ZMod 6)) ≠ 1 := by
    rw [Ne, outerExponent_eq_one_iff, isConjPowModulus_iff_pow_eq_pow,
      exponent_multiplicative_zmod]
    intro h
    exact absurd (h (a := 5) (b := 1) (by decide) (by decide) Nat.modEq_one
      (Multiplicative.ofAdd 1)) (by decide)
  exact ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left h1

-- `Q₈`: also of exponent `4`, but with outer exponent `1`.
example : outerExponent (QuaternionGroup 2) = 1 := by
  have hd : exponent (QuaternionGroup 2) = 4 := by
    rw [QuaternionGroup.exponent]
    norm_num
  rw [outerExponent_eq_one_iff, isConjPowModulus_iff_pow_eq_self, hd]
  intro a ha _ C
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  have hmod : a ≡ a % 4 [MOD exponent (QuaternionGroup 2)] := hd ▸ (Nat.mod_modEq a 4).symm
  rw [ConjClasses.pow_eq_pow_of_modEq _ hmod]
  -- `a mod 4` is `1` or `3`, and every element of `Q₈` is conjugate to its cube.
  have hcube : ∀ x : QuaternionGroup 2, IsConj x (x ^ 3) := by decide
  have : a % 4 = 1 ∨ a % 4 = 3 := by
    have := Nat.mod_lt a (show 0 < 4 by norm_num)
    have hodd := Nat.odd_iff.mp (Nat.coprime_two_right.mp (ha.coprime_dvd_right (by norm_num)))
    omega
  rcases this with h | h <;> rw [h, ConjClasses.mk_pow]
  · rw [pow_one]
  · exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (hcube g)).symm
