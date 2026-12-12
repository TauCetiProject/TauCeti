/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import TauCeti.Data.Rat.Lemmas

/-!
# The abc triple of a rational number

Writing a rational `q` in lowest terms as `a / c` with `a = q.num` and `c = q.den`, and setting
`b = c - a`, gives integers with `a + b = c`, pairwise coprime since `a` and `c` are
(`Rat.isCoprime_num_den`). This is how an abc triple is read off a rational number, as for the
`j`-invariant of an elliptic curve over `ℚ` divided by `1728`. The three integers are nonzero
exactly when `q ≠ 0` and `q ≠ 1`: `a = 0` means `q = 0` (`Rat.num_ne_zero`), `c` is a
denominator, and `b = 0` means `q = 1`. For `0 < q < 1` all three are positive, so `q` has the
form `m / (m + n)` for positive natural numbers `m` and `n`. The middle term is the numerator of
`1 - q`, whose denominator is `q.den`, so the abc triple of `q` is `(q.num, (1 - q).num, q.den)`.

## Main results

* `Rat.num_one_sub`: the numerator of `1 - q` is `q.den - q.num`.
* `Rat.den_sub_num_ne_zero`: `q.den - q.num ≠ 0` if and only if `q ≠ 1`.
* `Rat.pos_and_lt_one_iff_exists_eq_div_add`: a rational lies strictly between `0` and `1` if and
  only if it is `m / (m + n)` for positive natural numbers `m` and `n`.
-/

public section

namespace Rat

/-- The numerator of `1 - q` is the middle term `q.den - q.num` of the abc triple of `q`: the
fraction `(q.den - q.num) / q.den` is already in lowest terms. -/
@[simp]
theorem num_one_sub (q : ℚ) : (1 - q).num = q.den - q.num := by
  simpa [neg_add_eq_sub] using add_intCast_num (-q) 1

/-- The middle term `q.den - q.num` of the abc triple of `q` is nonzero if and only if `q ≠ 1`. -/
@[simp]
theorem den_sub_num_ne_zero (q : ℚ) : (q.den : ℤ) - q.num ≠ 0 ↔ q ≠ 1 := by
  rw [← num_one_sub, num_ne_zero, sub_ne_zero, ne_comm]

/-- A rational number lies strictly between `0` and `1` if and only if it has the form
`m / (m + n)` for positive natural numbers `m` and `n`; for such `q` one can take `m = q.num` and
`n = q.den - q.num`. -/
theorem pos_and_lt_one_iff_exists_eq_div_add {q : ℚ} :
    0 < q ∧ q < 1 ↔ ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧ q = (m : ℚ) / (m + n) := by
  refine ⟨fun ⟨h0, h1⟩ => ?_, ?_⟩
  · have hnum : 0 < q.num := Rat.num_pos.mpr h0
    have hden : q.num < q.den := Rat.num_lt_denom_iff.mpr h1
    refine ⟨q.num.toNat, q.den - q.num.toNat, by omega, by omega, ?_⟩
    have hle : q.num.toNat ≤ q.den := by omega
    rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
    have : ((q.num.toNat : ℕ) : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [this, Rat.num_div_den]
  · rintro ⟨m, n, hm, hn, rfl⟩
    have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hn' : (0 : ℚ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact ⟨div_pos hm' (add_pos hm' hn'),
      (div_lt_one₀ (add_pos hm' hn')).mpr (lt_add_of_pos_right _ hn')⟩

end Rat

end
