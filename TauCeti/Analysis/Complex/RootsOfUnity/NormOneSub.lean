/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The distance from `1` to a real multiple of a root of unity

Let `z ≠ 1` be a complex `m`-th root of unity. The points `z y` with a real number `y ≥ 0` form a
ray which does not contain `1`. This file bounds the distance `‖1 - z‖` from below by `4 / m` and
the distance `‖1 - z y‖` by `2 / m`. It also compares the distances for two values of `y`.

## Main results

* `Complex.four_div_natCast_le_norm_one_sub`: `4 / m ≤ ‖1 - z‖`.
* `Complex.two_div_natCast_le_norm_one_sub_mul`: `2 / m ≤ ‖1 - z y‖` for `y ≥ 0`.
* `Complex.norm_one_sub_mul_le_mul_exp`: `‖1 - z v‖ ≤ ‖1 - z y‖ exp(m (y - v))` for `v ≤ y` and
  `0 ≤ y`.
-/

public section

namespace Complex

variable {m : ℕ}

/-- An `m`-th root of unity `z ≠ 1` satisfies `4 / m ≤ ‖1 - z‖`. This is
`ZMod.le_norm_stdAddChar_sub_one` for a root of unity which is given by its equation. -/
theorem four_div_natCast_le_norm_one_sub {z : ℂ} (hz : z ^ m = 1) (hz₁ : z ≠ 1) :
    (4 : ℝ) / m ≤ ‖1 - z‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have : NeZero m := ⟨hm⟩
  obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_exp m hm).eq_pow_of_pow_eq_one hz
  have hchar : ZMod.stdAddChar (i : ZMod m) = z := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe, ← hi, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hi₀ : (i : ZMod m) ≠ 0 := fun h ↦ hz₁ (by rw [← hchar, h, AddChar.map_zero_eq_one])
  have hone : (1 : ℝ) ≤ (i : ZMod m).valMinAbs.natAbs :=
    Nat.one_le_cast.2 <| Nat.one_le_iff_ne_zero.2 <| Int.natAbs_ne_zero.2 <|
      (ZMod.valMinAbs_eq_zero _).not.2 hi₀
  calc (4 : ℝ) / m ≤ 4 * ((i : ZMod m).valMinAbs.natAbs : ℝ) / m := by
        gcongr
        linarith
    _ ≤ ‖ZMod.stdAddChar (i : ZMod m) - 1‖ := ZMod.le_norm_stdAddChar_sub_one _
    _ = ‖1 - z‖ := by rw [hchar, norm_sub_rev]

/-- An `m`-th root of unity `z ≠ 1` satisfies `2 / m ≤ ‖1 - z y‖` for every real `y ≥ 0`. -/
theorem two_div_natCast_le_norm_one_sub_mul {z : ℂ} (hz : z ^ m = 1) (hz₁ : z ≠ 1) {y : ℝ}
    (hy : 0 ≤ y) : (2 : ℝ) / m ≤ ‖1 - z * y‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hnorm : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hz hm
  have hreal : |1 - y| ≤ ‖1 - z * y‖ := by
    simpa [hnorm, abs_of_nonneg hy] using abs_norm_sub_norm_le (1 : ℂ) (z * y)
  have htwo : ‖1 - z‖ ≤ 2 * ‖1 - z * y‖ := by
    calc ‖1 - z‖ = ‖(1 - z * y) - z * ((1 - y : ℝ) : ℂ)‖ := by
          congr 1
          push_cast
          ring
      _ ≤ ‖1 - z * y‖ + ‖z * ((1 - y : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖1 - z * y‖ + |1 - y| := by
          rw [norm_mul, hnorm, one_mul, norm_real, Real.norm_eq_abs]
      _ ≤ 2 * ‖1 - z * y‖ := by linarith
  have h : 2 * ((2 : ℝ) / m) ≤ 2 * ‖1 - z * y‖ := by
    rw [← mul_div_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
    exact (four_div_natCast_le_norm_one_sub hz hz₁).trans htwo
  linarith

/-- Let `z ≠ 1` be an `m`-th root of unity and let `v ≤ y` be real numbers with `0 ≤ y`. Then the
norm of `1 - z v` is at most `exp(m (y - v))` times the norm of `1 - z y`. -/
theorem norm_one_sub_mul_le_mul_exp {z : ℂ} (hm : m ≠ 0) (hz : z ^ m = 1) (hz₁ : z ≠ 1) {v y : ℝ}
    (hy : 0 ≤ y) (hvy : v ≤ y) :
    ‖1 - z * v‖ ≤ ‖1 - z * y‖ * Real.exp (m * (y - v)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hone : 1 ≤ ‖1 - z * y‖ * m :=
    one_le_two.trans ((div_le_iff₀ hm').1 (two_div_natCast_le_norm_one_sub_mul hz hz₁ hy))
  calc ‖1 - z * v‖ = ‖(1 - z * y) + z * ((y - v : ℝ) : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ ‖1 - z * y‖ + 1 * (y - v) := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_eq_one_of_pow_eq_one hz hm, norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 hvy)]
    _ ≤ ‖1 - z * y‖ + ‖1 - z * y‖ * m * (y - v) := by
        gcongr
    _ = ‖1 - z * y‖ * (m * (y - v) + 1) := by ring
    _ ≤ ‖1 - z * y‖ * Real.exp (m * (y - v)) := by
        gcongr
        exact Real.add_one_le_exp _

end Complex
