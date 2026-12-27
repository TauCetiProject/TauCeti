/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-point form of Picone's inequality

For `a, b > 0` in a linearly ordered field, `(s² / a - t² / b) (a - b) ≤ (s - t)²`: the difference
of the two sides is `a b (s / a - t / b)²`. With the convention `x / 0 = 0` the inequality also
holds for `a, b ≥ 0`, provided that each numerator vanishes together with its denominator
(`TauCeti.sq_div_sub_sq_div_mul_sub_le_sub_sq`).

This is the pointwise inequality behind Picone's inequality `E(f² / u, u) ≤ E(f)` for the Dirichlet
form of a Markov chain.
-/

public section

namespace TauCeti

/-- **The two-point form of Picone's inequality**: `(s² / a - t² / b) (a - b) ≤ (s - t)²` for
`a, b ≥ 0`, if `s = 0` whenever `a = 0`, and `t = 0` whenever `b = 0`. Under these hypotheses a
fraction with denominator `0` is `0 / 0`, which is `0` by convention. -/
theorem sq_div_sub_sq_div_mul_sub_le_sub_sq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b s t : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (has : a = 0 → s = 0) (hbt : b = 0 → t = 0) :
    (s ^ 2 / a - t ^ 2 / b) * (a - b) ≤ (s - t) ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases hb.eq_or_lt with rfl | hb
    · simp [has rfl, hbt rfl]
    · simp [has rfl, hb.ne']
  rcases hb.eq_or_lt with rfl | hb
  · simp [hbt rfl, ha.ne']
  have h : (s - t) ^ 2 - (s ^ 2 / a - t ^ 2 / b) * (a - b) = a * b * (s / a - t / b) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ a * b * (s / a - t / b) ^ 2 := by positivity
  linarith

end TauCeti
