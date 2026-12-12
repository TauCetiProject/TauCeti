/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.RingTheory.LaurentSeries.Rescale

/-!
# The discriminant in a square root of the cusp parameter

Under `q = t²` the discriminant starts with `t² - 24 t⁴`. Both choices of square root
give the same Laurent series, with zero constant term.
-/

open UpperHalfPlane ModularForm TauCeti.ModularForm
open scoped LaurentSeries

example :
    let F := LaurentSeries.expand ℂ 2 (qExpansion 1 discriminant : ℂ⸨X⸩)
    F = (qExpansion 2 discriminant : ℂ⸨X⸩) ∧
      F.coeff 0 = 0 ∧ F.coeff 1 = 0 ∧ F.coeff 2 = 1 ∧
      F.coeff 3 = 0 ∧ F.coeff 4 = -24 ∧ F.coeff 5 = 0 ∧
      TauCeti.LaurentSeries.rescale (-1) F = F := by
  dsimp only
  have hF : LaurentSeries.expand ℂ 2 (qExpansion 1 discriminant : ℂ⸨X⸩) =
      (qExpansion 2 discriminant : ℂ⸨X⸩) := by
    simpa using (LaurentSeries.expand_coe (2 : ℕ+) (qExpansion 1 discriminant)).trans
      (congrArg (fun f : PowerSeries ℂ ↦ (f : ℂ⸨X⸩))
        (qExpansion_natCast_discriminant (N := 2)).symm)
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF, PowerSeries.coeff_coe]
    simpa using qExpansion_natCast_discriminant_coeff_of_lt (N := 2) (i := 0) (by decide)
  · rw [hF, PowerSeries.coeff_coe]
    simpa using qExpansion_natCast_discriminant_coeff_of_lt (N := 2) (i := 1) (by decide)
  · rw [hF, PowerSeries.coeff_coe]
    simpa using qExpansion_natCast_discriminant_coeff_self (N := 2)
  · exact LaurentSeries.coeff_expand_of_not_dvd _ _ (by norm_num)
  · simpa [PowerSeries.coeff_coe, discriminant_qExpansion_coeff_two] using
      LaurentSeries.coeff_expand_mul 2 (qExpansion 1 discriminant : ℂ⸨X⸩) 2
  · exact LaurentSeries.coeff_expand_of_not_dvd _ _ (by norm_num)
  · exact TauCeti.LaurentSeries.rescale_expand_of_pow_eq_one (by norm_num) _
