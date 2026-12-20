/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.LogForms
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine.Basic

/-!
# Logarithmic forms on the projective line
-/

public section

namespace TauCeti.Toric

variable (R : Type*) [CommRing R]

/-- The projective line formula models `H⁰(ℙ¹, Ω¹(log {0, ∞})) ≃ₗ[R] R`. -/
noncomputable def projectiveLineFanLogFormsOneEquiv : R ≃ₗ[R] fanLogForms R projectiveLineFan 1 :=
  fanLogFormsTopEquiv R isRegular_projectiveLineFan isComplete_projectiveLineFan
    (Pi.basisFun ℤ (Fin 1))

@[simp] theorem coe_projectiveLineFanLogFormsOneEquiv_apply (r : R) :
    (projectiveLineFanLogFormsOneEquiv R r :
      DeRham.Forms R (AddMonoidAlgebra R ((Fin 1 → ℤ) →+ ℤ)) 1) =
        r • toricVolumeForm R (Pi.basisFun ℤ (Fin 1)) := by
  unfold projectiveLineFanLogFormsOneEquiv
  rw [coe_fanLogFormsTopEquiv_apply]

end TauCeti.Toric
