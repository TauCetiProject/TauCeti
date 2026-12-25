/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Derivatives of shifted complex powers

Where `z - c` lies in the slit plane, the principal power `(z - c)^ρ` is holomorphic in `z`, and
its first two derivatives are `ρ (z - c)^ρ / (z - c)` and `ρ (ρ - 1) (z - c)^ρ / (z - c)²`. Written
with the same power `(z - c)^ρ`, rather than with `(z - c)^(ρ - 1)`, these formulas combine
directly in Euler-type equations whose coefficients are powers of `1 / (z - c)`.

## Main results

* `Complex.hasDerivAt_sub_cpow`: `d/dz (z - c)^ρ = ρ (z - c)^ρ / (z - c)`.
* `Complex.hasDerivAt_mul_sub_cpow_div`: `d/dz (ρ (z - c)^ρ / (z - c)) =
  ρ (ρ - 1) (z - c)^ρ / (z - c)²`.
-/

public section

namespace Complex

variable {c z : ℂ}

/-- The derivative of `(z - c)^ρ` where `z - c` lies in the slit plane, written with the same
power: `ρ (z - c)^ρ / (z - c)`. -/
theorem hasDerivAt_sub_cpow (hz : z - c ∈ slitPlane) (ρ : ℂ) :
    HasDerivAt (fun z => (z - c) ^ ρ) (ρ * (z - c) ^ ρ / (z - c)) z := by
  have h := ((hasDerivAt_id z).sub_const c).cpow_const (c := ρ) hz
  refine h.congr_deriv ?_
  rw [id_eq, cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one, mul_one, mul_div_assoc]

/-- The second derivative of `(z - c)^ρ` where `z - c` lies in the slit plane, written with the
same power: the derivative of `ρ (z - c)^ρ / (z - c)` is `ρ (ρ - 1) (z - c)^ρ / (z - c)²`. -/
theorem hasDerivAt_mul_sub_cpow_div (hz : z - c ∈ slitPlane) (ρ : ℂ) :
    HasDerivAt (fun z => ρ * (z - c) ^ ρ / (z - c)) (ρ * (ρ - 1) * (z - c) ^ ρ / (z - c) ^ 2)
      z := by
  have hz₀ := slitPlane_ne_zero hz
  refine (((hasDerivAt_sub_cpow hz ρ).const_mul ρ).div ((hasDerivAt_id z).sub_const c)
    hz₀).congr_deriv ?_
  simp only [id_eq]
  field_simp

end Complex
