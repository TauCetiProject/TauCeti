/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Relations and injectivity for signed powers

If two powers of a finite-order element are signed powers of `x` times a common base point,
eliminating the signs and `x` gives a congruence among the three exponents. This applies even
when some of the points coincide.

Powers with exponents `d - 2j`, for `0 ≤ j ≤ d`, are distinct if the order of the group
element exceeds `2d`.
-/

public section

/-- Two signed-power relations with a common base point give a modular weighted mean among the
exponents. The signs can be any elements with square one. -/
theorem IsOfFinOrder.add_mul_modEq_of_eq_mul_pow_mul {G : Type*} [CommMonoid G] {g x ε ε' : G}
    (hg : IsOfFinOrder g) {a b c i j : ℕ} (hij : i ≤ j) (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1)
    (hb : g ^ b = ε * x ^ i * g ^ a) (hc : g ^ c = ε' * x ^ j * g ^ a) :
    2 * j * b ≡ 2 * (j - i) * a + 2 * i * c [MOD orderOf g] := by
  have hb' : g ^ (2 * j * b) = x ^ (i * 2 * j) * g ^ (2 * j * a) := by
    have he := congrArg (fun y => (y ^ 2) ^ j) hb
    simpa only [mul_pow, hε, one_mul, ← pow_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using he
  have hc' : g ^ (2 * i * c) = x ^ (j * 2 * i) * g ^ (2 * i * a) := by
    have he := congrArg (fun y => (y ^ 2) ^ i) hc
    simpa only [mul_pow, hε', one_mul, ← pow_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using he
  have hpow : g ^ (2 * j * b + 2 * i * a) = g ^ (2 * i * c + 2 * j * a) := by
    rw [pow_add, pow_add, hb', hc', (by ac_rfl : i * 2 * j = j * 2 * i)]
    ac_rfl
  have hs := hg.pow_eq_pow_iff_modEq.1 hpow
  have hsplit : 2 * i * c + 2 * j * a = (2 * (j - i) * a + 2 * i * c) + 2 * i * a := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    have hle : 2 * i * a ≤ 2 * j * a := by gcongr
    omega
  rw [hsplit] at hs
  exact Nat.ModEq.add_right_cancel' _ hs

namespace TauCeti

/-- The powers with exponents `d - 2j`, for `0 ≤ j ≤ d`, are distinct when the order of
the group element is greater than `2d`. -/
theorem injective_zpow_sub_two_mul {G : Type*} [Group G] (d : ℕ) (x : G) (hx : 2 * d < orderOf x) :
    Function.Injective (fun j : Fin (d + 1) ↦ x ^ ((d : ℤ) - 2 * (j : ℕ))) := by
  intro i j hij
  have hpow : x ^ (2 * (i : ℕ)) = x ^ (2 * (j : ℕ)) := by
    have h := congrArg (fun z ↦ z⁻¹ * x ^ (d : ℤ)) hij
    simp only [zpow_sub, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel,
      mul_one] at h
    exact_mod_cast h
  have hi : 2 * (i : ℕ) < orderOf x := by omega
  have hj : 2 * (j : ℕ) < orderOf x := by omega
  have he := pow_injOn_Iio_orderOf (x := x) hi hj hpow
  exact Fin.ext (by omega)

end TauCeti
