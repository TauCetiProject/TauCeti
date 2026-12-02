/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hilbert's Theorem 90 for an involution of a commutative ring

Let `τ` be an involutive ring endomorphism of a commutative ring `R` that moves some element. If
`τ x * x = 1`, then `x * τ y = y` for some nonzero `y`; over a field this says `x = y / τ y`. This
is the elementary form of Hilbert's Theorem 90 for a quadratic extension, with explicit witnesses:
`y = 1 + x`, or `y = d - τ d` when `x = -1` and `τ d ≠ d`.

## Main results

* `TauCeti.exists_add_mul_apply_ne_zero`: if a map `τ : R → R` fixes `1` and moves some element
  `d`, then for every `x` there exists `z` with `z + x * τ z ≠ 0`.
* `TauCeti.exists_ne_zero_mul_apply_eq_of_apply_mul_self_eq_one`: if `τ x * x = 1`, then
  `x * τ y = y` for some `y ≠ 0`.

## References

* S. Lang, *Algebra*, third edition, Chapter VI, Theorem 6.3.
-/

public section

namespace TauCeti

/-- If a map `τ : R → R` fixes `1` and moves some element `d`, then for any `x : R` there exists
`z : R` with `z + x * τ z ≠ 0`. -/
theorem exists_add_mul_apply_ne_zero {R : Type*} [Ring R] {τ : R → R} (hτ1 : τ 1 = 1) {d : R}
    (hd : τ d ≠ d) (x : R) : ∃ z : R, z + x * τ z ≠ 0 := by
  by_cases hx₁ : x = -1
  · exact ⟨d, by simpa [hx₁, sub_eq_add_neg] using sub_ne_zero.mpr hd.symm⟩
  · exact ⟨1, fun h ↦ hx₁ (eq_neg_of_add_eq_zero_right (by simpa [hτ1] using h))⟩

variable {R : Type*} [CommRing R]

/-- **Hilbert's Theorem 90 for an involution.** Let `τ` be an involutive ring endomorphism of a
commutative ring `R` that moves some element `d`. If `τ x * x = 1`, then `x * τ y = y` for some
nonzero `y`; over a field this says `x = y / τ y`. One can take `y = 1 + x`, or `y = d - τ d` when
`x = -1`. -/
theorem exists_ne_zero_mul_apply_eq_of_apply_mul_self_eq_one {τ : R →+* R}
    (hτ : ∀ z, τ (τ z) = z) {d : R} (hd : τ d ≠ d) {x : R} (hx : τ x * x = 1) :
    ∃ y ≠ 0, x * τ y = y := by
  obtain ⟨z, hz⟩ := exists_add_mul_apply_ne_zero (map_one τ) hd x
  refine ⟨z + x * τ z, hz, ?_⟩
  rw [map_add, map_mul, hτ]
  linear_combination z * hx

end TauCeti
