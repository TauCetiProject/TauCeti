/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Prime

/-!
# The `5`-Weil number `(2 + i) / (2 - i)`

The complex numbers `2 + i` and `2 - i` are algebraic integers, and all their conjugates have
absolute value `√5`. So they are `5`-Weil numbers of weight `1`, and their quotient is a `5`-Weil
number of weight `0`.

## Main results

* `TauCeti.isPrimeWeilNumber_two_add_I_div_two_sub_I`: the quotient is a `5`-Weil number of weight
  `0`.
-/

public section

open Polynomial

namespace TauCeti

private theorem monic_sq_sub (R : Type*) [CommRing R] :
    (X ^ 2 - 4 * X + 5 : R[X]).Monic := by
  monicity!

/-- The value of `X ^ 2 - 4 * X + 5` at a complex number. -/
private theorem aeval_sq_sub (R : Type*) [CommRing R] [Algebra R ℂ] (z : ℂ) :
    aeval z (X ^ 2 - 4 * X + 5 : R[X]) = z ^ 2 - 4 * z + 5 := by
  simp [map_ofNat]

/-- A root of `X ^ 2 - 4 * X + 5` is a `5`-Weil number of weight `1`. -/
private theorem isPrimeWeilNumber_of_sq_sub {z : ℂ} (hz : z ^ 2 - 4 * z + 5 = 0) :
    IsPrimeWeilNumber 5 1 z := by
  refine IsWeilNumber.isPrimeWeilNumber ?_ ⟨X ^ 2 - 4 * X + 5, monic_sq_sub ℤ, by
    rw [← aeval_def, aeval_sq_sub, hz]⟩
  refine IsWeilNumber.of_aeval_eq_zero (P := X ^ 2 - 4 * X + 5) (by norm_num)
    (monic_sq_sub ℚ).ne_zero (by rw [aeval_sq_sub, hz]) fun w hw ↦ ?_
  have hw' : w ^ 2 - 4 * w + 5 = 0 :=
    (aeval_sq_sub ℚ w).symm.trans (mem_aroots.1 hw).2
  have hnorm : ‖w‖ = √5 :=
    norm_eq_sqrt_of_sq_sub_mul_add_eq_zero (t := 4) (by norm_num) (by simpa using hw')
  rw [hnorm, Real.sqrt_eq_rpow]
  norm_num

/-- The number `(2 + i) / (2 - i)` is a `5`-Weil number of weight `0`. -/
theorem isPrimeWeilNumber_two_add_I_div_two_sub_I :
    IsPrimeWeilNumber 5 0 ((2 + Complex.I) / (2 - Complex.I)) := by
  have h₁ : IsPrimeWeilNumber 5 1 (2 + Complex.I) :=
    isPrimeWeilNumber_of_sq_sub (by linear_combination Complex.I_sq)
  have h₂ : IsPrimeWeilNumber 5 1 (2 - Complex.I) :=
    isPrimeWeilNumber_of_sq_sub (by linear_combination Complex.I_sq)
  simpa [div_eq_mul_inv] using h₁.mul h₂.inv

end TauCeti
