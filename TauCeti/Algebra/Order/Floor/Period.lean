/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Floors of quotients by a period

For a period `p > 0` in a linearly ordered field with an integer floor, an element `c` that is not
an integer multiple of `p` lies strictly inside one window `(p k, p (k + 1))`, namely the one with
`k = ⌊c / p⌋`, and `c / p` is not an integer, so `⌈c / p⌉ = ⌊c / p⌋ + 1`. Shifting `c` by `p d`
with `d : ℤ` keeps it off the multiples of `p` and moves it `d` windows along.

With `p = 2π` these are the rates `c ∉ 2π ℤ` of the quadratic Hamiltonians `(c / 2) ‖y‖²` whose
one-periodic orbits are nondegenerate; the rate `π` is one of them, by
`TauCeti.self_ne_two_mul_self_mul_intCast`.

## Main results

* `TauCeti.self_ne_two_mul_self_mul_intCast`: a nonzero `x` is not an integer multiple of `2 x`.
* `TauCeti.ceil_div_eq_floor_div_add_one`: for `c ∉ p ℤ`, `⌈c / p⌉ = ⌊c / p⌋ + 1`.
* `TauCeti.mem_Ioo_mul_floor_div`: for `p > 0`, `c ∉ p ℤ` lies strictly inside the window
  `(p ⌊c / p⌋, p (⌊c / p⌋ + 1))`.
* `TauCeti.add_mul_intCast_ne`, `TauCeti.floor_add_mul_intCast_div`: the shift `c + p d` is again
  off the multiples of `p`, with `⌊(c + p d) / p⌋ = ⌊c / p⌋ + d`.
-/

public section

namespace TauCeti

/-- In a domain of characteristic zero, a nonzero element `x` is not an integer multiple of
`2 x`. -/
theorem self_ne_two_mul_self_mul_intCast {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {x : R} (hx : x ≠ 0) (k : ℤ) : x ≠ 2 * x * k := fun h ↦ by
  have h₁ : x * ((2 * k - 1 : ℤ) : R) = 0 := by push_cast; linear_combination -h
  have h₂ : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast (mul_eq_zero.1 h₁).resolve_left hx
  omega

/-- Shifting an element `c` that is not an integer multiple of `p` by `p d`, with `d : ℤ`, gives
again an element that is not an integer multiple of `p`. -/
theorem add_mul_intCast_ne {R : Type*} [CommRing R] {c p : R} (hc : ∀ k : ℤ, c ≠ p * k) (d : ℤ) :
    ∀ k : ℤ, c + p * d ≠ p * k :=
  fun k h ↦ hc (k - d) (by push_cast; linear_combination h)

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K] {c p : K}

/-- For an element `c` that is not an integer multiple of `p`, `c / p` is not an integer, so its
ceiling is its floor plus one. -/
theorem ceil_div_eq_floor_div_add_one (hp : p ≠ 0) (hc : ∀ k : ℤ, c ≠ p * k) :
    ⌈c / p⌉ = ⌊c / p⌋ + 1 := by
  rw [Int.ceil_eq_floor_add_one_iff_notMem]
  rintro ⟨k, hk⟩
  exact hc k (by rw [hk, mul_div_cancel₀ _ hp])

/-- For `p > 0`, an element `c` that is not an integer multiple of `p` lies strictly between
`p ⌊c / p⌋` and `p (⌊c / p⌋ + 1)`. -/
theorem mem_Ioo_mul_floor_div [IsStrictOrderedRing K] (hp : 0 < p) (hc : ∀ k : ℤ, c ≠ p * k) :
    c ∈ Set.Ioo (p * ⌊c / p⌋) (p * (⌊c / p⌋ + 1)) := by
  refine ⟨lt_of_le_of_ne ?_ (hc _).symm, ?_⟩
  · rw [← le_div_iff₀' hp]
    exact Int.floor_le _
  · rw [← div_lt_iff₀' hp]
    exact Int.lt_floor_add_one _

/-- Shifting `c` by `p d`, with `p ≠ 0` and `d : ℤ`, shifts `⌊c / p⌋` by `d`. -/
theorem floor_add_mul_intCast_div [IsStrictOrderedRing K] (hp : p ≠ 0) (c : K) (d : ℤ) :
    ⌊(c + p * d) / p⌋ = ⌊c / p⌋ + d := by
  rw [add_div, mul_div_cancel_left₀ _ hp, Int.floor_add_intCast]

end TauCeti
