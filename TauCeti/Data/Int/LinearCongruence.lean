/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.ModEq
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.Units

/-!
# Reduced integer solutions to linear congruences

A linear congruence with coefficient coprime to its modulus has a solution in the canonical
interval of representatives. For odd `n`, the congruence `2 * h ≡ 1 (mod n)` has the explicit
solution `h = (n + 1) / 2`.

## Main results

* `Int.exists_nonneg_lt_and_dvd_mul_sub`: an integer in `[0, m)` solving
  `a * r ≡ b (mod m)` when `a` is coprime to `m`.
* `Int.exists_lt_add_mul_modEq`: with `a` coprime to `0 < n`, every residue class modulo `n`
  contains `c + i * a` for some natural number `i < n`.
* `Int.two_mul_add_one_ediv_two_modEq`: for odd `n`, `2 * ((n + 1) / 2) ≡ 1 (mod n)`.
-/

public section

namespace Int

/-- **A reduced integer solution to a linear congruence.** With `a` coprime to `m` there is an
`r` in `[0, m)` solving `a * r ≡ b (mod m)`.

This is `ZMod.exists_dvd_sub_val_mul` repackaged from a residue class into its canonical integer
representative. -/
lemma exists_nonneg_lt_and_dvd_mul_sub (a b : ℤ) (m : ℕ) (hm_pos : 0 < m)
    (ham : Int.gcd a m = 1) :
    ∃ r : ℤ, 0 ≤ r ∧ r < m ∧ (m : ℤ) ∣ a * r - b := by
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hunit : IsUnit ((a : ℤ) : ZMod m) := Int.isUnit_intCast_iff_gcd_eq_one.mpr ham
  obtain ⟨r, hr⟩ := ZMod.exists_dvd_sub_val_mul m b a hunit
  refine ⟨(r.val : ℤ), Int.natCast_nonneg _, by exact_mod_cast r.val_lt, ?_⟩
  rw [← neg_sub, mul_comm]
  exact dvd_neg.mpr hr

/-- With `a` coprime to `0 < n`, every residue class modulo `n` contains `c + i * a` for some
natural number `i < n`: the steps `c, c + a, c + 2 a, …` meet every class modulo `n` within `n`
steps. -/
theorem exists_lt_add_mul_modEq (a : ℤ) {n : ℕ} (hn : 0 < n) (ha : Int.gcd a n = 1) (c d : ℤ) :
    ∃ i : ℕ, i < n ∧ c + i * a ≡ d [ZMOD n] := by
  obtain ⟨r, hr0, hrn, hdvd⟩ := exists_nonneg_lt_and_dvd_mul_sub a (d - c) n hn ha
  refine ⟨r.toNat, by omega, Int.modEq_iff_dvd.mpr ?_⟩
  rw [Int.toNat_of_nonneg hr0]
  convert hdvd.neg_right using 1
  ring

/-- For odd `n`, the integer `(n + 1) / 2` is an inverse of `2` modulo `n`. -/
theorem two_mul_add_one_ediv_two_modEq {n : ℤ} (hn : Odd n) : 2 * ((n + 1) / 2) ≡ 1 [ZMOD n] := by
  rw [two_mul_ediv_two_of_even hn.add_one]
  simp [Int.ModEq]

end Int
