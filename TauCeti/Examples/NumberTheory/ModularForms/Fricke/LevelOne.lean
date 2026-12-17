/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Fricke.LevelOne
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The auxiliary form `E₄ - 5 ^ 4 · V₅ E₄` at level `5`

At `p = 5` the Eisenstein series `E₄ = 1 + 240 q + ⋯` is congruent to `1` modulo `5`. The form
`g = E₄ - 5 ^ 4 · V₅ E₄` of level `Γ₁(5)` has `q`-coefficient `240`, of `5`-adic valuation one,
while its normalized Fricke image `𝒲₅ g = 25 · (V₅ E₄ - E₄)` has `q`-coefficient
`25 · (0 - 240) = -6000`, of `5`-adic valuation three. The latter equals `1 + 4 / 2`, so this
fixes the sign and scaling of the normalized Fricke operator in the bound
`v₅(𝒲₅ g) ≥ 1 + k / 2` of
`TauCeti.ModularForm.exists_qExpansion_normalizedFrickeOperator_E_sub_norm_coeff_le`.
-/

public section

open CongruenceSubgroup ModularForm Matrix.SpecialLinearGroup PowerSeries TauCeti UpperHalfPlane
open TauCeti.ModularForm (levelRaise)
open scoped MatrixGroups Pointwise

namespace TauCeti.Examples.FrickeLevelOne

/-- The level-one Eisenstein series `E₄`, viewed as a form for `Γ₁(1)`. -/
noncomputable abbrev E₄' : ModularForm ((Gamma1 1).map (mapGL ℝ)) 4 :=
  mcast rfl E₄ Gamma1_one_map_eq_SL

/-- `V₁` carries `Γ₁(5)` into `Γ₁(1)`. -/
theorem le_one : (Gamma1 5).map (mapGL ℝ) ≤
    ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ) :=
  Gamma1_map_le_conjAct_scaleGL_of_dvd (by norm_num)

/-- `V₅` carries `Γ₁(5)` into `Γ₁(1)`. -/
theorem le_five : (Gamma1 5).map (mapGL ℝ) ≤
    ConjAct.toConjAct (scaleGL 5)⁻¹ • (Gamma1 1).map (mapGL ℝ) :=
  Gamma1_map_le_conjAct_scaleGL_of_dvd (by norm_num)

-- The `q`-coefficient of `g = E₄ - 5 ^ 4 · V₅ E₄` is `240`.
example : (qExpansion 1
    ⇑(levelRaise 1 le_one E₄' - ((5 : ℕ) : ℂ) ^ (4 : ℤ) • levelRaise 5 le_five E₄')).coeff 1 =
      240 := by
  rw [qExpansion_levelRaise_one_sub_smul_levelRaise, map_sub, coeff_C_mul, coeff_expand]
  simp [E₄', E₄_qExpansion_coeff_one]

-- The `q`-coefficient of `𝒲₅ g = 25 · (V₅ E₄ - E₄)` is `-6000`.
example : (qExpansion 1 (normalizedFrickeOperator 4
    (levelRaise 1 le_one E₄' - ((5 : ℕ) : ℂ) ^ (4 : ℤ) • levelRaise 5 le_five E₄'))).coeff 1 =
      -6000 := by
  rw [qExpansion_normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise
      (by decide : Even (4 : ℤ)),
    coeff_C_mul, map_sub, coeff_expand]
  norm_num [E₄', E₄_qExpansion_coeff_one]

-- Their `5`-adic valuations are one and three.
example : padicValRat 5 240 = 1 ∧ padicValRat 5 (-6000) = 3 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h48 : padicValRat 5 48 = 0 := by
    have h := padicValRat.of_int (p := 5) (z := 48)
    rw [padicValInt.eq_zero_of_not_dvd (by norm_num)] at h
    simpa using h
  have h5 : padicValRat 5 5 = 1 := by simpa using padicValRat.self (p := 5) (by norm_num)
  constructor
  · rw [show (240 : ℚ) = 5 * 48 by norm_num, padicValRat.mul (by norm_num) (by norm_num), h5, h48]
    norm_num
  · rw [padicValRat.neg, show (6000 : ℚ) = 5 * (5 * (5 * 48)) by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.mul (by norm_num) (by norm_num), h5, h48]
    norm_num

end TauCeti.Examples.FrickeLevelOne
