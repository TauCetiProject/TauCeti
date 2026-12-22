/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable

/-!
# The formal q-expansion of E₂

This file records the formal power series whose coefficients are the q-expansion of the analytic
Eisenstein series `E₂`.
-/

public noncomputable section

open scoped ArithmeticFunction.sigma
open PowerSeries

namespace TauCeti

/-- The formal `E₂` series `1 - 24 ∑ σ₁(n)Xⁿ`. -/
noncomputable def formalE2 : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -24 * (σ 1 n : ℂ)

/-- The constant coefficient of the formal `E₂` series is one. -/
@[simp]
theorem coeff_zero_formalE2 : coeff 0 formalE2 = 1 := by
  simp [formalE2]

/-- Every positive coefficient of `formalE2` is the corresponding divisor sum times `-24`. -/
@[simp]
theorem coeff_succ_formalE2 (n : ℕ) : coeff (n + 1) formalE2 = -24 * (σ 1 (n + 1) : ℂ) := by
  simp [formalE2]

/-- The formal series `formalE2` is the coefficient series of Mathlib's analytic `E2`. -/
theorem hasSum_formalE2 (z : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦ coeff n formalE2 •
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) ^ n) (EisensteinSeries.E2 z) := by
  simpa [formalE2] using EisensteinSeries.hasSum_qExpansion_E2 (z := z)

end TauCeti
