/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from `Physlib/Relativity/SpeedOfLight.lean` (§§A–C, F.1 only;
the `WithDim` dimension and value sections §§D–F.2 are not ported)
(original copyright (c) 2024 Joseph Tooby-Smith).
Authors: Samyak Rai, Joseph Tooby-Smith, Eduardo Nava Hernandez
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# The Speed of Light

The speed of light in a vacuum, in a chosen but arbitrary system of units:
the type, its coercion to `ℝ`, the positivity lemmas, and the `One`
instance (units in which the speed of light is one).

-/

@[expose] public section

/-- The speed of light in a vacuum, in a chosen but arbitrary system of units. -/
structure SpeedOfLight where
  /-- The underlying value of the speed of light. -/
  val : ℝ
  pos : 0 < val

namespace SpeedOfLight

instance : Coe SpeedOfLight ℝ := ⟨SpeedOfLight.val⟩

@[simp]
lemma val_pos (c : SpeedOfLight) : 0 < (c : ℝ) := c.pos

@[simp]
lemma val_nonneg (c : SpeedOfLight) : 0 ≤ (c : ℝ) := le_of_lt c.pos

@[simp]
lemma val_ne_zero (c : SpeedOfLight) : (c : ℝ) ≠ 0 := ne_of_gt c.pos

/-- The instance of one for `SpeedOfLight`: the speed of light equal to `1`.
This is useful when working in units where the speed of light is one. -/
instance : One SpeedOfLight := ⟨1, by grind⟩

@[simp]
lemma val_one : (1 : SpeedOfLight).val = 1 := rfl

end SpeedOfLight
