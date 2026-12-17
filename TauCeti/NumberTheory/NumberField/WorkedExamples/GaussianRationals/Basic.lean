/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Basic

/-!
# The field `ℚ(i)`, presented by a square root of `−1`

In any ring, an element `θ` with minimal polynomial `X² + 1` over `ℤ` squares to `−1` and
is a unit. When `θ` is an algebraic integer generating a field `K` over `ℚ`, this gives a
presentation of the Gaussian rationals `K = ℚ(i)` with `[K : ℚ] = 2`.

## Main results

* `TauCeti.NumberField.GaussianRationals.minpoly_eq_X_sq_sub_C` expresses the polynomial
  in the form `X² − C d` used by the quadratic-field theory.
* `TauCeti.NumberField.GaussianRationals.sq_eq_neg_one` gives the identity `θ² = −1`.
* `TauCeti.NumberField.GaussianRationals.isUnit` shows that `θ` is a unit.
* `TauCeti.NumberField.GaussianRationals.finrank_eq_two` computes the degree of `ℚ(i)`.
-/

public section

open Polynomial NumberField

namespace TauCeti.NumberField.GaussianRationals

section Ring

variable {R : Type*} [Ring R] {θ : R} (hmin : minpoly ℤ θ = X ^ 2 + 1)

include hmin

/-- The minimal polynomial `X² + 1` in the quadratic presentation with radicand `−1`. -/
theorem minpoly_eq_X_sq_sub_C : minpoly ℤ θ = X ^ 2 - C (-1) := by
  rw [hmin, map_neg, map_one, sub_neg_eq_add]

/-- An element with minimal polynomial `X² + 1` over `ℤ` squares to `−1`. -/
theorem sq_eq_neg_one : θ ^ 2 = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [hmin, map_add, map_pow, aeval_X, map_one] using minpoly.aeval ℤ θ

/-- An element with minimal polynomial `X² + 1` over `ℤ` is a unit. -/
theorem isUnit : IsUnit θ := by
  rw [← isUnit_pow_iff two_ne_zero, sq_eq_neg_one hmin]
  exact isUnit_one.neg

end Ring

variable {K : Type*} [Field K] [CharZero K] {θ : 𝓞 K}

/-- A field generated over `ℚ` by an algebraic integer with minimal polynomial `X² + 1`
has degree two. -/
theorem finrank_eq_two (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Module.finrank ℚ K = 2 := by
  have : FiniteDimensional ℚ K :=
    (PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen).finite
  have : NumberField K := ⟨⟩
  exact finrank_rat_eq_two (minpoly_eq_X_sq_sub_C hmin) hgen

end TauCeti.NumberField.GaussianRationals
