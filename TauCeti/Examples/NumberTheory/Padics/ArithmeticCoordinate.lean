/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.IwasawaLog
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Arithmetic

/-!
# Examples of the arithmetic coordinate on p-adic units

The inverse of the arithmetic generator has coordinate `-1`. At two the sign of `-1` is
nontrivial even though its additive coordinate is zero.

At three, `norm_localIwasawaLog_four_padicThree` gives `‖log₃ 4‖ = 1 / 3`, so `log₃ 2 ≠ 0`.
-/

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

example : arithmeticAngularCoordinate p 1 = .ofAdd 0 := by simp

example : arithmeticAngularCoordinate p (arithmeticGenerator p)⁻¹ = .ofAdd (-1) := by simp

example : (arithmeticUnitsEquiv 2 (-1)).1 ≠ 1 ∧ arithmeticAngularCoordinate 2 (-1) = 1 := by
  rw [arithmeticUnitsEquiv_apply_fst, ne_eq, unitsToZModPow_eq_one_iff]
  exact ⟨neg_one_notMem_unitsPrincipal (by norm_num), arithmeticAngularCoordinate_neg_one⟩

/-- At the prime three the logarithm of `4 = 1 + 3` has norm `1 / 3`. -/
public theorem norm_localIwasawaLog_four_padicThree : ‖localIwasawaLog 3 ℚ_[3] 4‖ = 1 / 3 := by
  have h := norm_padicUnitLog_arithmeticGenerator 3
  rw [← localIwasawaLog_eq_padicUnitLog, coe_arithmeticGenerator] at h
  simp only [padicUnitsDepth_of_ne_two (by decide : 3 ≠ 2), pow_one, Padic.norm_p] at h
  rw [PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_natCast] at h
  norm_num only at h
  simpa using h

example : localIwasawaLog 3 ℚ_[3] 2 ≠ 0 := by
  intro he
  have h := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padic 3)
  have h4 := h.map_pow (x := 2) (by norm_num) 2
  norm_num only [he] at h4
  have hn := norm_localIwasawaLog_four_padicThree
  norm_num [h4] at hn

end TauCeti
