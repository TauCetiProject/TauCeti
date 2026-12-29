/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-!
# Nearest vertices under odd subdivisions

In coarse grid units an integer fine vertex has coordinate `a / n`. For odd subdivision
factor `n`, its nearest coarse vertex is unique. Moreover rounding through an intermediate
grid agrees with direct rounding whenever the intermediate grid subdivides each coarse
interval into an odd number of parts. This applies at every level of the triadic grids.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
  {n : ℕ}

/-- In fine grid units the rounding error for an odd subdivision is at least half a step
below half the coarse spacing. -/
theorem abs_sub_mul_round_div_le (a : ℤ) (hn : Odd n) :
    |(a : K) - n * round ((a : K) / n)| ≤ ((n : K) - 1) / 2 := by
  have hp : (0 : K) < n := by exact_mod_cast hn.pos
  have h := abs_sub_round ((a : K) / n)
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  have hi : (2 : ℤ) * |a - n * round ((a : K) / n)| ≤ n := by
    have h' : 2 * |(a : K) - n * round ((a : K) / n)| ≤ n := by linarith
    exact_mod_cast h'
  have hs : (2 : ℤ) * |a - n * round ((a : K) / n)| + 1 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hs' : 2 * |(a : K) - n * round ((a : K) / n)| + 1 ≤ n := by exact_mod_cast hs
  linarith

/-- For odd subdivision factors the rounded vertex is strictly closer than every other
integer vertex. -/
theorem abs_sub_round_div_lt (a b : ℤ) (hn : Odd n) (hb : round ((a : K) / n) ≠ b) :
    |(a : K) / n - round ((a : K) / n)| < |(a : K) / n - b| := by
  have hp : (0 : K) < n := by exact_mod_cast hn.pos
  have h := abs_sub_mul_round_div_le (K := K) a hn
  by_contra! he
  apply hb
  have hl : |(a : K) / n - b| < 1 / 2 := by
    apply he.trans_lt
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith
  rw [abs_lt] at hl
  exact round_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Rounding first to an intermediate grid with an odd number of steps per coarse
interval gives the same vertex as rounding directly to the coarse grid. -/
theorem round_round_div_of_odd (x : K) (hn : Odd n) :
    round ((round x : K) / n) = round (x / n) := by
  have hp : (0 : K) < n := by exact_mod_cast hn.pos
  have h := abs_le.mp (abs_sub_mul_round_div_le (K := K) (round x) hn)
  obtain ⟨hl, hu⟩ := round_eq_iff.mp (rfl : round x = round x)
  symm
  apply round_eq_iff.mpr
  constructor
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

end TauCeti
