/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reals off the multiples of `2π`

A real number `c` that is not a multiple of `2π` lies strictly inside one window
`(2π k, 2π (k + 1))`, namely the one with `k = ⌊c / 2π⌋`, and `c / 2π` is not an integer. Shifting
`c` by `2π d` with `d : ℤ` keeps it off the multiples of `2π` and moves it `d` windows along.
These are the rates `c ∉ 2π ℤ` of the quadratic Hamiltonians `(c / 2) ‖y‖²` whose one-periodic
orbits are nondegenerate.

## Main results

* `TauCeti.pi_ne_two_pi_mul`: `π` is not a multiple of `2π`.
* `TauCeti.ceil_div_two_div_pi`: for `c ∉ 2π ℤ`, `⌈c / 2 / π⌉ = ⌊c / 2π⌋ + 1`.
* `TauCeti.mem_Ioo_floor_div_two_pi`: `c ∉ 2π ℤ` lies strictly inside the window
  `(2π ⌊c / 2π⌋, 2π (⌊c / 2π⌋ + 1))`.
* `TauCeti.add_two_pi_mul_intCast_ne`, `TauCeti.floor_add_two_pi_mul_intCast_div`: the shift
  `c + 2π d` is again off the multiples of `2π`, with `⌊(c + 2π d) / 2π⌋ = ⌊c / 2π⌋ + d`.
-/

public section

namespace TauCeti

open Real

/-- The real number `π` is not a multiple of `2π`. -/
theorem pi_ne_two_pi_mul (k : ℤ) : π ≠ 2 * π * k := fun h ↦ by
  have h₁ : (1 : ℝ) = 2 * k := mul_left_cancel₀ pi_ne_zero (by linarith)
  have h₂ : (1 : ℤ) = 2 * k := by exact_mod_cast h₁
  omega

/-- For a real number `c` that is not a multiple of `2π`, `c / 2π` is not an integer, so its
ceiling is its floor plus one. -/
theorem ceil_div_two_div_pi {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) :
    ⌈c / 2 / π⌉ = ⌊c / (2 * π)⌋ + 1 := by
  rw [div_div, Int.ceil_eq_floor_add_one_iff_notMem]
  rintro ⟨k, hk⟩
  exact hc k (by rw [hk]; field_simp)

/-- A real number `c` that is not a multiple of `2π` lies strictly between `2π ⌊c / 2π⌋` and
`2π (⌊c / 2π⌋ + 1)`. -/
theorem mem_Ioo_floor_div_two_pi {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) :
    c ∈ Set.Ioo (2 * π * ⌊c / (2 * π)⌋) (2 * π * (⌊c / (2 * π)⌋ + 1)) := by
  have h2π : 0 < 2 * π := by positivity
  refine ⟨lt_of_le_of_ne ?_ (hc _).symm, ?_⟩
  · rw [← le_div_iff₀' h2π]
    exact Int.floor_le _
  · rw [← div_lt_iff₀' h2π]
    exact Int.lt_floor_add_one _

/-- Shifting a real number `c` that is not a multiple of `2π` by `2π d`, with `d : ℤ`, gives
again a real number that is not a multiple of `2π`. -/
theorem add_two_pi_mul_intCast_ne {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) (d : ℤ) :
    ∀ k : ℤ, c + 2 * π * d ≠ 2 * π * k :=
  fun k h ↦ hc (k - d) (by push_cast; linarith)

/-- Shifting a real number `c` by `2π d`, with `d : ℤ`, shifts `⌊c / 2π⌋` by `d`. -/
theorem floor_add_two_pi_mul_intCast_div (c : ℝ) (d : ℤ) :
    ⌊(c + 2 * π * d) / (2 * π)⌋ = ⌊c / (2 * π)⌋ + d := by
  rw [add_div, mul_div_cancel_left₀ _ (by positivity : 2 * π ≠ 0), Int.floor_add_intCast]

end TauCeti
