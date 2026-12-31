/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Complex conjugation on the closed unit disc

`TauCeti.closedUnitDiscConj` restricts complex conjugation to a self-homeomorphism of the
closed unit disc. Its coercion to the ambient plane is given by
`TauCeti.coe_closedUnitDiscConj_apply`.
-/

public section

noncomputable section

open ComplexConjugate Metric

namespace TauCeti

/-- Complex conjugation as a self-homeomorphism of the closed unit disc. -/
def closedUnitDiscConj : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  Complex.conjLIE.toHomeomorph.sets (by
    rw [LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.preimage_closedBall, map_zero])

/-- The closed unit disc homeomorphism acts by complex conjugation on its points. -/
@[simp]
theorem coe_closedUnitDiscConj_apply (z : closedBall (0 : ℂ) 1) :
    (closedUnitDiscConj z : ℂ) = conj (z : ℂ) := by
  rw [closedUnitDiscConj, Homeomorph.subtype_apply_coe, LinearIsometryEquiv.coe_toHomeomorph,
    Complex.conjLIE_apply]

end TauCeti
