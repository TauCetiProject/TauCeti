/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of the extended natural floor

The floor `⌊r⌋ₑ : ℕ∞` of an extended nonnegative real `r` (`ENat.floor`) is a measurable function
of `r`. This complements Mathlib's measurability of `Nat.floor` and `Int.floor`. It lets the
number of points of an integer-valued measure in a set, read off from its mass as `⌊μ A⌋ₑ`, be
used as a measurable function of the measure.
-/

public section

open Set

namespace ENat

/-- The extended natural floor `⌊r⌋ₑ` is a measurable function of `r : ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_floor : Measurable (floor : ENNReal → ℕ∞) :=
  ENat.measurable_iff.2 fun _ ↦ (ordConnected_singleton.preimage_mono floor_mono).measurableSet

end ENat
