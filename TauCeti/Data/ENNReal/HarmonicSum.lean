/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv

/-!
# Harmonic sums in `[0, ∞]`

The harmonic sum of `x` and `y` in `[0, ∞]` is `(x⁻¹ + y⁻¹)⁻¹`. For positive real numbers it is
`x y / (x + y)`. As a function of `y` it is the *harmonic truncation* of `x` at `y`: a smooth
replacement for `min x y`, which increases with `y`. Its limit is in
`TauCeti.Topology.Instances.ENNReal.HarmonicSum`.

## Main statements

* `ENNReal.inv_inv_ofReal_add_inv_ofReal`: the harmonic sum of two positive real numbers.
* `ENNReal.monotone_inv_inv_add_inv`, `ENNReal.monotone_inv_inv_add_inv_ofReal`: the harmonic
  truncation of `x` at `y` increases with `y`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- The harmonic sum of two positive real numbers, computed in `[0, ∞]`:
`(a⁻¹ + b⁻¹)⁻¹ = a b / (a + b)`. -/
theorem inv_inv_ofReal_add_inv_ofReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((ENNReal.ofReal a)⁻¹ + (ENNReal.ofReal b)⁻¹)⁻¹ = ENNReal.ofReal (a * b / (a + b)) := by
  rw [← ofReal_inv_of_pos ha, ← ofReal_inv_of_pos hb, ← ofReal_add (by positivity) (by positivity),
    ← ofReal_inv_of_pos (by positivity), inv_add_inv ha.ne' hb.ne', inv_div]

/-- The harmonic truncation `(x⁻¹ + y⁻¹)⁻¹` of `x` at `y` increases with `y`. -/
theorem monotone_inv_inv_add_inv (x : ℝ≥0∞) : Monotone fun y : ℝ≥0∞ ↦ (x⁻¹ + y⁻¹)⁻¹ :=
  fun _ _ h ↦ by dsimp only; gcongr

/-- The harmonic truncation `(x⁻¹ + N⁻¹)⁻¹` of `x` at a real number `N` increases with `N`. -/
theorem monotone_inv_inv_add_inv_ofReal (x : ℝ≥0∞) :
    Monotone fun N : ℝ ↦ (x⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹ :=
  (monotone_inv_inv_add_inv x).comp ofReal_mono

end ENNReal
