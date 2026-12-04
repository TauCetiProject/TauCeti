/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absorbing a fractional power of the left side

After Hölder's inequality one often reaches `S ≤ C A ^ (1/p) S ^ (1 - 1/p)`, with the unknown `S`
on both sides. For `0 < p`, `0 ≤ C` and `0 ≤ A`, the factor `S ^ (1 - 1/p)` can be absorbed:
`S ≤ C ^ p A`. For `S > 0` divide by `S ^ (1 - 1/p)` to get `S ^ (1/p) ≤ C A ^ (1/p)` and raise
both sides to the power `p`; for `S ≤ 0` the conclusion holds because its right side is
nonnegative. This is the closing step of Hardy-type inequalities proved through Hölder's
inequality, such as `TauCeti.sum_range_hardy_le`. It is the real-valued, raised-to-the-power form
of `ENNReal.rpow_one_sub_le_of_le_mul_rpow`.

## Main results

* `Real.le_rpow_mul_of_le_mul_rpow_mul_rpow`: if `S ≤ C (A ^ (1/p) S ^ (1 - 1/p))` with `0 < p`,
  `0 ≤ C` and `0 ≤ A`, then `S ≤ C ^ p A`.
-/

public section

namespace Real

/-- **Absorbing `S ^ (1 - 1/p)`.** For `0 < p`, `0 ≤ C` and `0 ≤ A`, if
`S ≤ C (A ^ (1/p) S ^ (1 - 1/p))`, then `S ≤ C ^ p A`. -/
theorem le_rpow_mul_of_le_mul_rpow_mul_rpow {p C A S : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (h : S ≤ C * (A ^ p⁻¹ * S ^ (1 - p⁻¹))) : S ≤ C ^ p * A := by
  rcases le_or_gt S 0 with hS | hSpos
  · exact hS.trans (by positivity)
  have hsplit : S ^ p⁻¹ * S ^ (1 - p⁻¹) = S := by
    rw [← rpow_add hSpos, add_sub_cancel, rpow_one]
  have hSq : 0 < S ^ (1 - p⁻¹) := rpow_pos_of_pos hSpos _
  -- Cancel `S ^ (1 - 1/p)`: `S ^ (1/p) ≤ C A ^ (1/p)`.
  have hroot : S ^ p⁻¹ ≤ C * A ^ p⁻¹ := by
    have h1 : S ^ p⁻¹ * S ^ (1 - p⁻¹) ≤ C * A ^ p⁻¹ * S ^ (1 - p⁻¹) := by
      rw [hsplit, mul_assoc]
      exact h
    exact le_of_mul_le_mul_right h1 hSq
  have hfin := rpow_le_rpow (rpow_nonneg hSpos.le _) hroot hp.le
  rwa [rpow_inv_rpow hSpos.le hp.ne', mul_rpow hC (rpow_nonneg hA _),
    rpow_inv_rpow hA hp.ne'] at hfin

end Real
