/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.CosCoordinates
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The billiard map in the coordinates `(s, v)`: checks

Checks for `TauCeti.ConvexTable.isMonotoneTwistMap_billiardLiftCos_symm` on the circle
`TauCeti.ConvexTable.circle R` of radius `R`, whose lift is `F(s, δ) = (s + 2Rδ, δ)` on the open
strip:

* in the coordinates `(s, v)`, `v = cos δ`, the lift of the circle is
  `(s, v) ↦ (s + 2R arccos v, v)`, and its inverse is a monotone twist map of the open strip
  `ℝ × (−1, 1)` with period `2πR`;
* its twist is negative: `∂s₁/∂v = −2R/√(1 − v²) = −2R/sin δ`, while `∂s₁/∂δ = 2R`;
* the lift `τ_ℓ^{−1} ∘ F` in the coordinates `(s, δ)` is also a monotone twist map.
-/

public section

noncomputable section

open Set TauCeti ConvexTable
open scoped ContDiff

namespace TauCeti.Examples.ConvexTableCosCoordinates

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- The inverse of the billiard lift of the circle in the coordinates `(s, v)` is a monotone twist
map of the open strip `ℝ × (−1, 1)`. -/
example :
    IsMonotoneTwistMap (2 * Real.pi * R) (Ioo (-1) 1)
      ((circle R).billiardLiftCos (n := ∞) (by simp)).symm :=
  (circle R).isMonotoneTwistMap_billiardLiftCos_symm le_top _

/-- In the coordinates `(s, v)` the billiard lift of the circle is
`(s, v) ↦ (s + 2R arccos v, v)`. -/
theorem billiardLiftCos_circle (s : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1) 1) :
    (circle R).billiardLiftCos (n := ∞) (by simp) (s, v) = (s + 2 * R * Real.arccos v, v) := by
  have hδ : Real.arccos v ∈ Ioo 0 Real.pi := Real.cosPartialHomeomorph.map_target hv
  rw [billiardLiftCos_apply, billiardLift_circle R s hδ, Real.cos_arccos hv.1.le hv.2.le]

/-- On the circle, `∂s₁/∂v = −2R/√(1 − v²)`. -/
example (s : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt (fun v' => ((circle R).billiardLiftCos (n := ∞) (by simp) (s, v')).1)
      (-(2 * R / √(1 - v ^ 2))) v := by
  have h : (fun v' => s + 2 * R * Real.arccos v') =ᶠ[nhds v]
      fun v' => ((circle R).billiardLiftCos (n := ∞) (by simp) (s, v')).1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with v' hv'
    rw [billiardLiftCos_circle R s hv']
  refine HasDerivAt.congr_of_eventuallyEq ?_ h.symm
  refine (((Real.hasDerivAt_arccos hv.1.ne' hv.2.ne).const_mul (2 * R)).const_add s).congr_deriv ?_
  ring

/-- At `v = cos δ`, `√(1 − v²) = sin δ`, so on the circle `∂s₁/∂v = −2R/sin δ`, while
`∂s₁/∂δ = 2R`. -/
example {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    -(2 * R / √(1 - Real.cos δ ^ 2)) = -(2 * R / Real.sin δ) := by
  rw [← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hδ.1.le hδ.2.le)]

/-- The lift `τ_ℓ^{−1} ∘ F` of the circle in the coordinates `(s, δ)` is also a monotone twist map
of the open strip `ℝ × (0, π)`. -/
example :
    IsMonotoneTwistMap (2 * Real.pi * R) (Ioo 0 Real.pi)
      (((circle R).billiardLiftPartialDiffeomorph (n := ∞) (by simp)).toOpenPartialHomeomorph
        |>.transHomeomorph (stripDeck (2 * Real.pi * R) (-1) ℝ)) :=
  ((circle R).isMonotoneTwistMap_billiardLiftPartialDiffeomorph le_top _).transHomeomorph_stripDeck
    (-1)

end TauCeti.Examples.ConvexTableCosCoordinates
