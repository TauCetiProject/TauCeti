/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The coordinate function of the circle as a unit

The coordinate function `z ↦ z` of the unit circle, `Circle.coordinate`, is a unitary element of
`C(S¹, ℂ)`. This file defines the corresponding unit of the algebra `C(S¹, ℂ)`, whose inverse is the
conjugate function.

## Main definitions

* `TauCeti.circleCoordinateUnit`: the coordinate function `z` as a unit of `C(S¹, ℂ)`. Its integral
  powers are the functions `z ↦ zᵏ` (`TauCeti.circleCoordinateUnit_zpow_apply`).
-/

public section

namespace TauCeti

/-- The coordinate function `z ↦ z` of the circle, as an invertible continuous function. -/
noncomputable def circleCoordinateUnit : C(Circle, ℂ)ˣ :=
  Unitary.toUnits ⟨Circle.coordinate, Circle.coordinate_mem_unitary⟩

/-- The underlying function of the unit `z` is the coordinate function. -/
@[simp] theorem coe_circleCoordinateUnit :
    (circleCoordinateUnit : C(Circle, ℂ)) = Circle.coordinate :=
  (rfl)

/-- The inverse of the unit `z` is the conjugate of the coordinate function. -/
@[simp] theorem coe_inv_circleCoordinateUnit :
    (↑circleCoordinateUnit⁻¹ : C(Circle, ℂ)) = star Circle.coordinate :=
  (rfl)

/-- The integral powers of the unit `z` are the functions `z ↦ zᵏ`. -/
@[simp] theorem circleCoordinateUnit_zpow_apply (k : ℤ) (z : Circle) :
    (↑(circleCoordinateUnit ^ k) : C(Circle, ℂ)) z = (z : ℂ) ^ k := by
  cases k with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, ← inv_pow, ← Circle.coe_inv_eq_conj]

end TauCeti
