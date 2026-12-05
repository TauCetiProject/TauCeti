/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.MonotoneTwist
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit

/-!
# The billiard map is a monotone twist map: checks

Checks for `TauCeti.ConvexTable.isMonotoneTwistMap_billiardLiftPartialDiffeomorph`:

* the billiard lift of the circle of radius `R`, a table of class `C^∞`, is a monotone twist map
  of the open strip `ℝ × (0, π)` with period `2πR`;
* on the circle the twist `∂s₁/∂δ`, the first component of the derivative of the lift in the
  direction `(0, 1)`, is `2R` at every point of the strip, as the exit parameter is
  `s₁ = s + 2Rδ` (`TauCeti.ConvexTable.exitParam_circle`).
-/

public section

noncomputable section

open Set TauCeti ConvexTable
open scoped ContDiff

namespace TauCeti.Examples.ConvexTableMonotoneTwist

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- The billiard lift of the circle, as a `C^∞` diffeomorphism of the open strip, is a monotone
twist map of the open strip. -/
example :
    IsMonotoneTwistMap (2 * Real.pi * R) (Ioo 0 Real.pi)
      ((circle R).billiardLiftPartialDiffeomorph (n := ∞) (by simp)).toOpenPartialHomeomorph :=
  (circle R).isMonotoneTwistMap_billiardLiftPartialDiffeomorph le_top _

/-- On the circle, `∂s₁/∂δ = 2R` at every point of the strip. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (fderiv ℝ (circle R).billiardLift (s, δ) (0, 1)).1 = 2 * R := by
  rw [(circle R).fderiv_billiardLift_apply_zero_one_fst le_top hδ]
  have he : (circle R).exitParam s =ᶠ[nhds δ] fun δ' => s + 2 * R * δ' := by
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with δ' hδ'
    exact exitParam_circle R s (Ioo_subset_Icc_self hδ')
  rw [he.deriv_eq]
  simp

end TauCeti.Examples.ConvexTableMonotoneTwist
