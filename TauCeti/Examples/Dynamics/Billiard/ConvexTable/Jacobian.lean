/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Jacobian

/-!
# The Jacobian of the billiard ball map on the circle: checks

Checks for `TauCeti.ConvexTable.det_fderiv_billiardLift` on the circle of radius `R`,
whose billiard lift is `F(s, δ) = (s + 2Rδ, δ)`: there `δ₁ = δ`, so
`det DF = sin δ / sin δ = 1`, the determinant of `[[1, 2R], [0, 1]]`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableJacobian

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- On the circle the billiard lift has Jacobian determinant `1`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (fderiv ℝ (circle R).billiardLift (s, δ)).det = 1 := by
  rw [(circle R).det_fderiv_billiardLift le_top hδ, billiardLift_circle R s hδ]
  exact div_self (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne'

end TauCeti.Examples.ConvexTableJacobian
