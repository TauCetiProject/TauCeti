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
  finite numbers, and of two positive real numbers.
* `ENNReal.monotone_inv_inv_add_inv`, `ENNReal.monotone_inv_inv_add_inv_ofReal`: the harmonic
  truncation of `x` at `y` increases with `y`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- The parallel sum of two finite numbers: `(a⁻¹ + b⁻¹)⁻¹ = a b / (a + b)`, also if one of them
is `0`. This fails for `a = ∞` and `b = 1`: the parallel sum is `1`, and `∞ / ∞ = 0`. -/
theorem inv_inv_add_inv {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (a⁻¹ + b⁻¹)⁻¹ = a * b / (a + b) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have h : a⁻¹ + b⁻¹ = (a + b) / (a * b) := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (.inl ha0) (.inl ha), add_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel ha0 ha, one_mul, mul_left_comm, ENNReal.mul_inv_cancel hb0 hb, mul_one,
      add_comm]
  rw [h, ENNReal.inv_div (.inl (mul_ne_top ha hb)) (.inl (mul_ne_zero ha0 hb0))]

/-- The parallel sum of two positive real numbers, computed in `[0, ∞]`:
`(a⁻¹ + b⁻¹)⁻¹ = a b / (a + b)`. -/
theorem inv_inv_ofReal_add_inv_ofReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((ENNReal.ofReal a)⁻¹ + (ENNReal.ofReal b)⁻¹)⁻¹ = ENNReal.ofReal (a * b / (a + b)) := by
  rw [inv_inv_add_inv ofReal_ne_top ofReal_ne_top, ← ofReal_mul ha.le, ← ofReal_add ha.le hb.le,
    ← ofReal_div_of_pos (add_pos ha hb)]

/-- The harmonic truncation `(x⁻¹ + y⁻¹)⁻¹` of `x` at `y` increases with `y`. -/
theorem monotone_inv_inv_add_inv (x : ℝ≥0∞) : Monotone fun y : ℝ≥0∞ ↦ (x⁻¹ + y⁻¹)⁻¹ :=
  fun _ _ h ↦ by dsimp only; gcongr

/-- The harmonic truncation `(x⁻¹ + N⁻¹)⁻¹` of `x` at a real number `N` increases with `N`. -/
theorem monotone_inv_inv_add_inv_ofReal (x : ℝ≥0∞) :
    Monotone fun N : ℝ ↦ (x⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹ :=
  (monotone_inv_inv_add_inv x).comp ofReal_mono

end ENNReal
