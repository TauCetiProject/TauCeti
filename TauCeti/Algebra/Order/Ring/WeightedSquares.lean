/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Positivity of a weighted sum of two squares

In a linearly ordered ring, the weighted sum of squares `c₁² s₁ + c₂² s₂` is positive as soon as
each weight `sᵢ` is positive unless its coefficient `cᵢ` vanishes, and not both `cᵢ` vanish. This
is the scalar by which the external product of two elliptic symbols, with coefficients `cᵢ` and
normalizations `sᵢ`, is inverted up to a scalar.

## Main results

* `TauCeti.sq_mul_add_sq_mul_pos`: the positivity above.
-/

public section

namespace TauCeti

/-- If for each `i` either `cᵢ = 0` or `0 < sᵢ`, and one of the `cᵢ` is nonzero, then
`0 < c₁² s₁ + c₂² s₂`. -/
theorem sq_mul_add_sq_mul_pos {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {c₁ c₂ s₁ s₂ : R} (h₁ : c₁ = 0 ∨ 0 < s₁) (h₂ : c₂ = 0 ∨ 0 < s₂) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    0 < c₁ ^ 2 * s₁ + c₂ ^ 2 * s₂ := by
  have hle {c s : R} (h : c = 0 ∨ 0 < s) : 0 ≤ c ^ 2 * s := by
    rcases h with rfl | h
    · simp
    · exact mul_nonneg (sq_nonneg c) h.le
  rcases hc with hc | hc
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_ne_zero hc) (h₁.resolve_left hc)) (hle h₂)
  · exact add_pos_of_nonneg_of_pos (hle h₁)
      (mul_pos (sq_pos_of_ne_zero hc) (h₂.resolve_left hc))

end TauCeti
