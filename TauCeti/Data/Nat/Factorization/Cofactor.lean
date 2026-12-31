/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.PadicValNat

/-!
# The decomposition `n = p ^ v * d` with `p ∤ d`

Every `n ≠ 0` is of the form `p ^ v * d` with `p ∤ d`, for `p ≠ 1`
(`Nat.exists_eq_pow_mul_and_not_dvd` in Mathlib). This file gives the version for positive integers,
the uniqueness of `v` and `d` as an equivalence (from Mathlib's `Nat.maxPowDvdDiv_of_pow_mul_eq`),
and the behaviour under multiplication by `p`. The number `p` need not be prime.

## Main results

* `Nat.pow_mul_eq_pow_mul_iff_of_not_dvd`: the pair `(v, d)` is unique.
* `Nat.exists_mul_eq_pow_mul_iff`: for `p ∤ d`, the numbers `p ^ v * d` are closed under
  multiplication and division by `p`.
* `PNat.exists_eq_pow_mul_and_not_dvd`: the decomposition of a positive integer, with `d` a positive
  integer.
-/

public section

namespace Nat

variable {p d e m v w : ℕ}

/-- The decomposition of a number as `p ^ v * d` with `p ∤ d` is unique. -/
theorem pow_mul_eq_pow_mul_iff_of_not_dvd (hp : p ≠ 0) (hd : ¬p ∣ d) (he : ¬p ∣ e) :
    p ^ v * d = p ^ w * e ↔ v = w ∧ d = e := by
  refine ⟨fun h ↦ ?_, fun ⟨hv, hd⟩ ↦ by rw [hv, hd]⟩
  have h0 : p ^ v * d ≠ 0 := mul_ne_zero (pow_ne_zero v hp) (by rintro rfl; exact hd (dvd_zero p))
  exact Prod.mk.inj ((maxPowDvdDiv_of_pow_mul_eq h0 rfl hd).symm.trans
    (maxPowDvdDiv_of_pow_mul_eq h0 h.symm he))

/-- For `p ∤ d`, the numbers `p ^ v * d` are closed under multiplication and division by `p`. -/
theorem exists_mul_eq_pow_mul_iff (hp : p ≠ 0) (hd : ¬p ∣ d) :
    (∃ v, p * m = p ^ v * d) ↔ ∃ v, m = p ^ v * d := by
  constructor
  · rintro ⟨_ | v, hv⟩
    · exact absurd ⟨m, by rw [hv, pow_zero, one_mul]⟩ hd
    · exact ⟨v, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
        (by rw [hv, pow_succ', mul_assoc])⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v + 1, by rw [pow_succ', mul_assoc]⟩

end Nat

/-- A positive integer is of the form `p ^ v * d` with a positive integer `d` not divisible by `p`,
for `p ≠ 1`. -/
theorem PNat.exists_eq_pow_mul_and_not_dvd (n : ℕ+) {p : ℕ} (hp : p ≠ 1) :
    ∃ (v : ℕ) (d : ℕ+), ¬p ∣ (d : ℕ) ∧ (n : ℕ) = p ^ v * d := by
  obtain ⟨v, d, hd, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.ne_zero p hp
  exact ⟨v, ⟨d, Nat.pos_of_ne_zero fun h0 ↦ hd (h0 ▸ dvd_zero p)⟩, hd, h⟩
