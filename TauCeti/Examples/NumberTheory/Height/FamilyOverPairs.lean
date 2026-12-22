/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula
import TauCeti.NumberTheory.Height.NumberField

/-!
# Constant families at two and one half

These two positive rationals have the same absolute logarithmic Weil height, but the
least admissible bounds for their constant families have opposite signs.
-/

open NumberField TauCeti.PrimePadicIso

example (c : ℝ) : HeightLe (fun _ ↦ (2 : ℂ)) c ↔ -Real.log 2 ≤ c := by
  simpa [neg_le] using (heightLe_ratCast_iff (q := 2) (by norm_num) (c := c))

example (c : ℝ) : HeightLe (fun _ ↦ (1 / 2 : ℂ)) c ↔ Real.log 2 ≤ c := by
  simpa [one_div, Real.log_inv] using
    (heightLe_ratCast_iff (q := 2⁻¹) (by norm_num) (c := c))

example : absLogHeight₁ (2 : ℂ) = Real.log 2 ∧ absLogHeight₁ (1 / 2 : ℂ) = Real.log 2 := by
  simp [one_div]
