/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Basic

/-!
# The complex conjugation homeomorphism

`Complex.conjCLE.toHomeomorph` and its inverse both have complex conjugation as their underlying
function. The generic coercion rules reduce these functions to `⇑Complex.conjCAE`, and
`Complex.coe_conjCAE` simplifies that coercion.
-/

public section

open scoped ComplexConjugate

namespace Complex

/-- The function underlying `Complex.conjCAE` is complex conjugation. -/
@[simp] theorem coe_conjCAE : ⇑conjCAE = (conj : ℂ → ℂ) :=
  funext conjCAE_apply

/-- The homeomorphism induced by conjugation acts as complex conjugation. -/
theorem coe_conjCLE_toHomeomorph : ⇑conjCLE.toHomeomorph = (conj : ℂ → ℂ) := by
  rw [ContinuousLinearEquiv.coe_toHomeomorph, ContinuousAlgEquiv.coe_coeCLE, coe_conjCAE]

/-- The inverse of the conjugation homeomorphism acts as complex conjugation. -/
theorem coe_conjCLE_toHomeomorph_symm : ⇑conjCLE.toHomeomorph.symm = (conj : ℂ → ℂ) := by
  rw [ContinuousLinearEquiv.coe_symm_toHomeomorph, conjCLE_symm,
    ContinuousAlgEquiv.coe_coeCLE, coe_conjCAE]

end Complex
