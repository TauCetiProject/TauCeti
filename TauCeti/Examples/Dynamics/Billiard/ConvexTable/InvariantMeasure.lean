/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.InvariantMeasure

/-!
# The billiard map off the phase cylinder: checks

Checks for the values of `TauCeti.ConvexTable.billiardMap` off the phase cylinder
`A = AddCircle ℓ × (0, π)`, which `TauCeti.ConvexTable.measurable_billiardMap` handles and the
phase measure does not charge, on the unit circle, where `T(s, δ) = (s + 2δ, δ)` on `A`:

* the state `(0, 5π/2)` lies in none of the pieces `δ ∈ (π, 2π) ∪ {0}`, `δ ≡ π` modulo `2π`; the
  map sends it to `(π, π/2)`, the image of `(0, π/2)`;
* for `δ = 3π/2` the direction points out of the disc and the exit parameter is `s`;
* for `δ = π` the exit parameter is the junk value `0`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableInvariantMeasure

/-- The unit circle has positive perimeter `2π`. -/
instance instFactPosTwoPiMulOne : Fact (0 < 2 * Real.pi * 1) := ⟨by positivity⟩

/-- On the unit circle the state `(0, 5π/2)` goes to `(π, π/2)`, the image of `(0, π/2)`. -/
example : (circle 1).billiardLift (0, 5 * Real.pi / 2) = (Real.pi, Real.pi / 2) := by
  have h := (circle 1).billiardLift_add_int_mul_two_pi 0 (Real.pi / 2) 1
  rw [show Real.pi / 2 + ((1 : ℤ) : ℝ) * (2 * Real.pi) = 5 * Real.pi / 2 by push_cast; ring] at h
  rw [h, billiardLift_circle 1 0 ⟨by positivity, by linarith [Real.pi_pos]⟩]
  ext <;> ring

/-- On the unit circle, the direction at the angle `3π/2` points out of the disc and the exit
parameter is `s`. -/
example (s : ℝ) : ((circle 1).billiardLift (s, 3 * Real.pi / 2)).1 = s := by
  refine (circle 1).billiardLift_fst_of_sin_neg ?_
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

/-- On the unit circle, the exit parameter at the angle `π` is the junk value `0`. -/
example (s : ℝ) : ((circle 1).billiardLift (s, Real.pi)).1 = 0 :=
  (circle 1).billiardLift_fst_of_cos_eq_neg_one Real.cos_pi

end TauCeti.Examples.ConvexTableInvariantMeasure
