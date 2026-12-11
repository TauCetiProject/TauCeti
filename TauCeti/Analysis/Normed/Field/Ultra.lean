/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Ultrametric normed fields from algebra maps

A normed field is ultrametric as soon as the image of some algebra's scalars lies in its
closed unit ball, since the natural numbers then lie there too. This is the algebra-map form
of Mathlib's `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`.

In an ultrametric normed field, relative closeness passes to quotients: if `a'` and `b'` are
relatively `ε`-close to `a` and `b ≠ 0`, and `‖b'‖ = ‖b‖`, then `a' / b'` is relatively `ε`-close
to `a / b` (`IsUltrametricDist.norm_div_sub_div_le`).
-/

public section

namespace IsUltrametricDist

/-- A normed field is ultrametric if an algebra's scalars lie in its closed unit ball. -/
theorem isUltrametricDist_of_forall_norm_algebraMap_le_one {R C : Type*}
    [CommSemiring R] [NormedField C] [Algebra R C]
    (hR : ∀ r : R, ‖algebraMap R C r‖ ≤ 1) : IsUltrametricDist C :=
  isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
    simpa using hR (n : R)

/-- In an ultrametric normed field, if `a'` and `b'` are relatively `ε`-close to `a` and `b ≠ 0`,
and `‖b'‖ = ‖b‖`, then `a' / b'` is relatively `ε`-close to `a / b`. -/
theorem norm_div_sub_div_le {M : Type*} [NormedField M] [IsUltrametricDist M] {a b a' b' : M}
    {ε : ℝ} (hb : b ≠ 0) (ha : ‖a' - a‖ ≤ ε * ‖a‖) (hb' : ‖b' - b‖ ≤ ε * ‖b‖)
    (hbb : ‖b'‖ = ‖b‖) : ‖a' / b' - a / b‖ ≤ ε * ‖a / b‖ := by
  have hb'0 : b' ≠ 0 := norm_ne_zero_iff.mp (hbb ▸ norm_ne_zero_iff.mpr hb)
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsplit : a' / b' - a / b = ((a' - a) * b + a * (b - b')) / (b' * b) := by
    field_simp
    ring
  have hnum : ‖(a' - a) * b + a * (b - b')‖ ≤ ε * ‖a‖ * ‖b‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ha hnb.le
    · rw [norm_mul, norm_sub_rev]
      calc ‖a‖ * ‖b' - b‖ ≤ ‖a‖ * (ε * ‖b‖) := mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
        _ = ε * ‖a‖ * ‖b‖ := by ring
  rw [hsplit, norm_div, norm_mul, hbb, norm_div, div_le_iff₀ (mul_pos hnb hnb)]
  calc ‖(a' - a) * b + a * (b - b')‖ ≤ ε * ‖a‖ * ‖b‖ := hnum
    _ = ε * (‖a‖ / ‖b‖) * (‖b‖ * ‖b‖) := by field_simp

end IsUltrametricDist
