/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv

/-!
# Parallel sums in `[0, ∞]`

The parallel sum of `x` and `y` in `[0, ∞]` is `(x⁻¹ + y⁻¹)⁻¹`. For finite `x` and `y` it is
`x y / (x + y)`. As a function of `y` it is the *harmonic truncation* of `x` at `y`: a smooth
replacement for `min x y`, which increases with `y`. Its limit is in
`TauCeti.Topology.Instances.ENNReal.ParallelSum`.

## Main statements

* `ENNReal.inv_inv_add_inv`, `ENNReal.inv_inv_ofReal_add_inv_ofReal`: the parallel sum of two
  finite numbers, and of two nonnegative real numbers.
* `ENNReal.monotone_inv_inv_add_inv`, `ENNReal.monotone_inv_inv_add_inv_ofReal`: the harmonic
  truncation of `x` at `y` increases with `y`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- The parallel sum of two finite numbers: `(a⁻¹ + b⁻¹)⁻¹ = a b / (a + b)`, also if one of them
is `0`. This fails for `a = ∞` and `b = 1`: the parallel sum is `1`, and `∞ / ∞ = 0`. -/
theorem inv_inv_add_inv {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (a⁻¹ + b⁻¹)⁻¹ = a * b / (a + b) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have h := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (_root_.inv_add_inv ha hb)
  simp only [coe_add, coe_inv ha, coe_inv hb, coe_div (mul_ne_zero ha hb), coe_mul] at h
  rw [h, ENNReal.inv_div (by simp) (by simp [ha, hb])]

/-- The parallel sum of two nonnegative real numbers, computed in `[0, ∞]`:
`(a⁻¹ + b⁻¹)⁻¹ = a b / (a + b)`. -/
theorem inv_inv_ofReal_add_inv_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((ENNReal.ofReal a)⁻¹ + (ENNReal.ofReal b)⁻¹)⁻¹ = ENNReal.ofReal (a * b / (a + b)) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rw [inv_inv_add_inv ofReal_ne_top ofReal_ne_top, ← ofReal_mul ha, ← ofReal_add ha hb,
    ← ofReal_div_of_pos (add_pos_of_pos_of_nonneg ha' hb)]

/-- The harmonic truncation `(x⁻¹ + y⁻¹)⁻¹` of `x` at `y` increases with `y`. -/
theorem monotone_inv_inv_add_inv (x : ℝ≥0∞) : Monotone fun y : ℝ≥0∞ ↦ (x⁻¹ + y⁻¹)⁻¹ :=
  fun _ _ h ↦ by dsimp only; gcongr

/-- The harmonic truncation `(x⁻¹ + N⁻¹)⁻¹` of `x` at a real number `N` increases with `N`. -/
theorem monotone_inv_inv_add_inv_ofReal (x : ℝ≥0∞) :
    Monotone fun N : ℝ ↦ (x⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹ :=
  (monotone_inv_inv_add_inv x).comp ofReal_mono

end ENNReal
