/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.LogForms
public import TauCeti.Geometry.Toric.Algebraic.Fan.Point

/-!
# Top forms on the point fan

For the rank-zero point fan, the chart-intersection model of logarithmic forms in degree zero
is linearly equivalent to the coefficient ring `R`.
-/

public section

namespace TauCeti.Toric

variable (R : Type*) [CommRing R]

/-- The rank-zero fan formula models `H⁰(Spec R, Ω⁰(log ∅)) ≃ₗ[R] R`. -/
noncomputable def pointFanLogFormsZeroEquiv : R ≃ₗ[R] fanLogForms R pointFan 0 :=
  fanLogFormsTopEquiv R isRegular_pointFan isComplete_pointFan (Pi.basisFun ℤ (Fin 0))

@[simp] theorem coe_pointFanLogFormsZeroEquiv_apply (r : R) :
    (pointFanLogFormsZeroEquiv R r :
      DeRham.Forms R (AddMonoidAlgebra R ((Fin 0 → ℤ) →+ ℤ)) 0) =
        r • toricVolumeForm R (Pi.basisFun ℤ (Fin 0)) := by
  unfold pointFanLogFormsZeroEquiv
  rw [coe_fanLogFormsTopEquiv_apply]

end TauCeti.Toric
