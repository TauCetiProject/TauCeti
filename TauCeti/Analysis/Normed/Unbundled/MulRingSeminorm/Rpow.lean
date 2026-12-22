/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Powers of a multiplicative seminorm

For a multiplicative seminorm `f` on a ring and `t ∈ [0, 1]`, the function equal to `f r ^ t` where
`f r ≠ 0` and to `0` where `f r = 0` is again a multiplicative seminorm,
`MulRingSeminorm.rpow f t`. For `0 < t` it is simply `r ↦ f r ^ t`
(`MulRingSeminorm.rpow_apply_of_pos`); for `t = 0` it is `0` on the kernel of `f` and `1`
elsewhere. The triangle inequality follows from the concavity estimate
`(a + b) ^ t ≤ a ^ t + b ^ t` for `t ∈ [0, 1]`.
-/

public section

open unitInterval

namespace MulRingSeminorm

variable {R : Type*} [NonAssocRing R]

/-- The `t`-th power of a multiplicative seminorm `f`, for `t ∈ [0, 1]`: the seminorm equal to
`f r ^ t` where `f r ≠ 0` and to `0` on the kernel of `f`. -/
noncomputable def rpow (f : MulRingSeminorm R) (t : I) : MulRingSeminorm R where
  toFun r := if f r = 0 then 0 else f r ^ (t : ℝ)
  map_zero' := by simp
  add_le' r s := by
    have hle (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
        (a + b) ^ (t : ℝ) ≤
          (if a = 0 then 0 else a ^ (t : ℝ)) + if b = 0 then 0 else b ^ (t : ℝ) := by
      rcases ha.eq_or_lt with rfl | ha
      · simp [(zero_add b ▸ hab).ne']
      rcases hb.eq_or_lt with rfl | hb
      · simp [ha.ne']
      simpa [ha.ne', hb.ne'] using
        Real.rpow_add_le_add_rpow ha.le hb.le (nonneg t) (le_one t)
    by_cases hrs : f (r + s) = 0
    · simp only [hrs, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    simp only [hrs, ↓reduceIte]
    have hpos : 0 < f r + f s := ((apply_nonneg f _).lt_of_ne' hrs).trans_le (map_add_le_add f r s)
    exact (Real.rpow_le_rpow (apply_nonneg f _) (map_add_le_add f r s) (nonneg t)).trans
      (hle _ _ (apply_nonneg f r) (apply_nonneg f s) hpos)
  neg' r := by simp
  map_one' := by simp
  map_mul' r s := by
    rcases eq_or_ne (f r) 0 with hr | hr
    · simp [hr]
    rcases eq_or_ne (f s) 0 with hs | hs
    · simp [hs]
    simp [hr, hs, Real.mul_rpow (apply_nonneg f r) (apply_nonneg f s)]

theorem rpow_apply (f : MulRingSeminorm R) (t : I) (r : R) :
    f.rpow t r = if f r = 0 then 0 else f r ^ (t : ℝ) :=
  (rfl)

/-- For `t > 0`, the `t`-th power of `f` is `r ↦ f r ^ t`. -/
theorem rpow_apply_of_pos (f : MulRingSeminorm R) {t : I} (ht : 0 < t) (r : R) :
    f.rpow t r = f r ^ (t : ℝ) := by
  rw [rpow_apply]
  split_ifs with hr
  · rw [hr, Real.zero_rpow (Subtype.coe_lt_coe.2 ht).ne']
  · rfl

@[simp]
theorem rpow_apply_of_ne_zero (f : MulRingSeminorm R) (t : I) {r : R} (hr : f r ≠ 0) :
    f.rpow t r = f r ^ (t : ℝ) :=
  ite_eq_right hr

@[simp]
theorem rpow_one (f : MulRingSeminorm R) : f.rpow 1 = f :=
  ext fun r ↦ by simp [rpow_apply_of_pos f zero_lt_one]

end MulRingSeminorm
