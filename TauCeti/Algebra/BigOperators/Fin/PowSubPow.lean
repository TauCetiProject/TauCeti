/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Products of differences of powers of a unit

Let `u` be a unit of a commutative ring such that every `u ^ a - 1` with `0 < a < t` divides
`x ^ h`. Then each `u ^ a - u ^ k` with `a ≠ k` below `t` divides `x ^ h`, so for `t + 2 ≤ y` and
`n ∣ x ^ (3 * h)` the product of `n` with the `u ^ a - u ^ k` over `k ≠ a` divides `x ^ (y * h)`
(`Units.mul_prod_pow_sub_pow_dvd`).

## References

This follows `New.Selmer.mul_prod_pow_sub_pow_dvd` in
`src/New/Congruences/FirstOrder/TrianglePrimes.lean`, folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), stated there for `ℤ_ℓ` and `x = ℓ`.
-/

public section

open Finset

/-- Let `u` be a unit of a commutative ring such that every `u ^ a - 1` with `0 < a < t` divides
`x ^ h`, and let `t + 2 ≤ y`. If `n` divides `x ^ (3 * h)`, then `n` times the product of the
`u ^ a - u ^ k` over the `k < t` other than a given `a < t` divides `x ^ (y * h)`. -/
theorem Units.mul_prod_pow_sub_pow_dvd {R : Type*} [CommRing R] {x : R} {t y h : ℕ} {u : Rˣ}
    (hy : t + 2 ≤ y) (hu : ∀ a ∈ Set.Ioo 0 t, (u ^ a).val - 1 ∣ x ^ h) (a : Fin t) {n : R}
    (hn : n ∣ x ^ (3 * h)) :
    n * ∏ k ∈ {a}ᶜ, ((u ^ a.val).val - (u ^ k.val).val) ∣ x ^ (y * h) := by
  have h_lt (b k : Fin t) (hkb : k < b) : (u ^ b.val).val - (u ^ k.val).val ∣ x ^ h := by
    rw [← Nat.sub_add_cancel hkb.le, pow_add, Units.val_mul, ← sub_one_mul, Units.mul_right_dvd]
    exact hu _ ⟨Nat.sub_pos_of_lt hkb, by omega⟩
  have h_ne (k : Fin t) (hk : k ∈ ({a}ᶜ : Finset (Fin t))) :
      (u ^ a.val).val - (u ^ k.val).val ∣ x ^ h := by
    rcases (show k ≠ a by simpa using hk).lt_or_gt with hlt | hgt
    · exact h_lt a k hlt
    · simpa using (h_lt k a hgt).neg_left
  calc
    n * ∏ k ∈ {a}ᶜ, ((u ^ a.val).val - (u ^ k.val).val) ∣
      x ^ (3 * h) * ∏ _k ∈ ({a}ᶜ : Finset (Fin t)), x ^ h :=
      mul_dvd_mul hn (prod_dvd_prod_of_dvd _ _ h_ne)
    _ = x ^ ((3 + (t - 1)) * h) := by
      simp only [prod_const, card_compl, card_singleton, Fintype.card_fin, ← pow_mul, ← pow_add]
      rw [add_mul, mul_comm h]
    _ ∣ x ^ (y * h) := pow_dvd_pow _ (Nat.mul_le_mul_right h (by grind [a.isLt]))
