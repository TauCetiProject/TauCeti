/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.FieldTheory.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.Basic

/-!
# The field `ℚ(√2)`

In any ring, an element `θ` with minimal polynomial `X² − 2` over `ℤ` squares to `2`.
If such an algebraic integer generates `K` over `ℚ`, then `K = ℚ(√2)` has degree two.

## Main results

* `TauCeti.NumberField.Sqrt2.minpoly_eq_X_sq_sub_C` gives the radicand form `X² − C 2`.
* `TauCeti.NumberField.Sqrt2.sq_eq_two`: `θ² = 2`.
* `TauCeti.NumberField.Sqrt2.finrank_eq_two`: `[K : ℚ] = 2`.
-/

public section

open Polynomial NumberField

namespace TauCeti.NumberField.Sqrt2

section Ring

variable {R : Type*} [Ring R] {θ : R} (hmin : minpoly ℤ θ = X ^ 2 - 2)

include hmin

/-- The minimal polynomial `X² − 2` in the quadratic presentation with radicand `2`. -/
theorem minpoly_eq_X_sq_sub_C : minpoly ℤ θ = X ^ 2 - C 2 := by
  rw [hmin, map_ofNat]

/-- An element with minimal polynomial `X² − 2` over `ℤ` squares to `2`. -/
theorem sq_eq_two : θ ^ 2 = 2 := by
  rw [Algebra.pow_eq_algebraMap_of_minpoly_eq_X_pow_sub_C (minpoly_eq_X_sq_sub_C hmin), map_ofNat]

end Ring

variable {K : Type*} [Field K] [CharZero K] {θ : 𝓞 K}

/-- `ℚ(√2)` has degree `2`. -/
theorem finrank_eq_two (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Module.finrank ℚ K = 2 :=
  finrank_rat_eq_two (minpoly_eq_X_sq_sub_C hmin) hgen

end TauCeti.NumberField.Sqrt2
