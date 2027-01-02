/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Abs

import Mathlib.Tactic.Linarith

/-!
# Half-integers in ordered fields

An integer cast into a linearly ordered field and translated by one half has square at least
one quarter and is outside the range of the integer cast. The bound applies coordinatewise to
vectors whose coordinates are half-integers.
-/

public section

namespace Int

/-- The square of an integer translated by one half is at least one quarter. -/
theorem quarter_le_cast_add_half_sq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (z : ℤ) : (1 / 4 : K) ≤ ((z : K) + 1 / 2) ^ 2 := by
  have hz : z ≤ -1 ∨ 0 ≤ z := by omega
  rcases hz with hz | hz
  · have hq : (z : K) ≤ -1 := by exact_mod_cast hz
    nlinarith
  · have hq : (0 : K) ≤ z := by exact_mod_cast hz
    nlinarith

/-- Every half-integer has absolute value at least one half. -/
theorem half_le_abs_cast_add_half {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (z : ℤ) : (1 / 2 : K) ≤ |(z : K) + 1 / 2| := by
  have h := quarter_le_cast_add_half_sq (K := K) z
  rw [← sq_abs] at h
  nlinarith [abs_nonneg ((z : K) + 1 / 2)]

end Int

namespace TauCeti

/-- An integer translated by one half is outside the range of the integer cast. -/
theorem notMem_range_intCast_of_halfInteger {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : K}
    (hx : ∃ k : ℤ, x = (k : K) + 1 / 2) : x ∉ Set.range (Int.cast : ℤ → K) := by
  rintro ⟨m, hm⟩
  obtain ⟨k, hk⟩ := hx
  have hcast : 2 * (m : K) = 2 * (k : K) + 1 := by linarith
  have he : (2 * m : ℤ) = 2 * k + 1 := by exact_mod_cast hcast
  omega

end TauCeti
