/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-!
# Rounding to a lattice

In a linearly ordered field with an integer floor, the point `a + h ⌊(x - a) / h⌋` of the lattice
`a + h ℤ` next to `x` is at distance at most `|h|` from `x`, for a span `h ≠ 0` of any sign
(`TauCeti.abs_add_mul_floor_sub_div_sub_le`). So it tends to `x` as the span tends to `0` through
nonzero values (`TauCeti.tendsto_add_mul_floor_sub_div`, in
`TauCeti.Topology.Algebra.Order.Floor`).
-/

public section

namespace TauCeti

/-- The point `a + h ⌊(x - a) / h⌋` of the lattice `a + h ℤ` is at distance at most `|h|` from `x`,
for a span `h ≠ 0` of any sign. -/
theorem abs_add_mul_floor_sub_div_sub_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K] (a : K) {h : K} (hh : h ≠ 0) (x : K) :
    |a + h * ⌊(x - a) / h⌋ - x| ≤ |h| := by
  have hx : a + h * ⌊(x - a) / h⌋ - x = -(h * Int.fract ((x - a) / h)) := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ hh]
    ring
  rw [hx, abs_neg, abs_mul, Int.abs_fract]
  exact mul_le_of_le_one_right (abs_nonneg h) (Int.fract_lt_one _).le

end TauCeti
