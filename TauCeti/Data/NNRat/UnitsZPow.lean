/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Positivity

/-!
# Integer powers of a natural number, from `ℚ≥0` to a semiring

Let `q` be a natural number whose image in a semiring `A` is a unit `u`. A relation between
natural numbers `a / c = q ^ k` in `ℚ≥0`, with `k` an integer, holds in `A` in the form
`a = u ^ k * c`. This is how a modulus computed in `ℚ≥0`, for instance a ratio of indices of
subgroups, becomes a value of a character with coefficients in `A`.

## Main results

* `TauCeti.natCast_eq_val_zpow_mul_of_div_eq_zpow`: if `a / c = q ^ k` in `ℚ≥0` with `c ≠ 0`,
  then `a = u ^ k * c` in `A`.
-/

public section

namespace TauCeti

/-- If `a / c = q ^ k` in `ℚ≥0` with `c ≠ 0`, then `a = u ^ k * c` in a semiring in which the unit
`u` is the image of `q`. -/
theorem natCast_eq_val_zpow_mul_of_div_eq_zpow {A : Type*} [Semiring A] {a c q : ℕ} (hc : c ≠ 0)
    {u : Aˣ} (hu : (u : A) = q) {k : ℤ} (h : (a : ℚ≥0) / c = (q : ℚ≥0) ^ k) :
    (a : A) = ((u ^ k : Aˣ) : A) * c := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hu
  have hc' : (c : ℚ≥0) ≠ 0 := by exact_mod_cast hc
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have ha : a = q ^ n * c := by
      rw [zpow_natCast, div_eq_iff hc'] at h
      exact_mod_cast h
    simp [ha, hu]
  · have hc'' : c = q ^ n * a := by
      rw [zpow_neg, zpow_natCast, div_eq_iff hc', eq_comm,
        inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
      exact_mod_cast h
    rw [zpow_neg, zpow_natCast, Units.eq_inv_mul_iff_mul_eq]
    simp [hc'', hu]

end TauCeti
