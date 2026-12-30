/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax

/-!
# Truncation inequalities in unbundled ordered monoids

In a linearly ordered additive magma with zero whose addition is monotone on both sides,
truncation `x ↦ min x b` at a nonnegative height `b` is subadditive on nonnegative elements:
`min w b ≤ min u b + min v b` whenever `w ≤ u + v`.

## Main results

* `TauCeti.min_le_min_add_min`: truncation at a height `0 ≤ b` is subadditive on nonnegative
  elements, `min w b ≤ min u b + min v b` for `w ≤ u + v`.
-/

public section

namespace TauCeti

/-- Truncation at a nonnegative height `b` is subadditive on nonnegative elements:
`min w b ≤ min u b + min v b` whenever `w ≤ u + v`. -/
theorem min_le_min_add_min {α : Type*} [AddZeroClass α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {u v w b : α} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hw : w ≤ u + v) : min w b ≤ min u b + min v b := by
  rw [min_add, add_min]
  exact le_min (le_min ((min_le_left _ _).trans hw)
    ((min_le_right _ _).trans (le_add_of_nonneg_left hu)))
    ((min_le_right _ _).trans (le_add_of_nonneg_right (le_min hv hb)))

end TauCeti
