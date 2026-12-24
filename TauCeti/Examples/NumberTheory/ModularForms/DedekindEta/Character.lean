/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.DedekindEta.Character
import TauCeti.NumberTheory.ModularForms.LevelOne.CubeRootJ

/-!
# Checks for the characters of `SL(2, ℤ)` and division by `η^{2j}`

* The cubic character of `E₄ / η⁸` is `(ε²)⁻⁴`, which the classification identifies with
  `(ε²)⁸`, since `-4 ≡ 8 (mod 12)`; it is not `(ε²)⁴`.
* Run backwards, the division criterion recovers a level-one form from a form with character:
  `E₄ / η⁸` is holomorphic, transforms by `(ε²)⁻⁴` in weight `0` and grows at most exponentially at
  `i∞`, so `(E₄ / η⁸) · η⁸ = E₄` is a weak form of weight `4` for `SL(2, ℤ)`.
-/

public section

open Complex UpperHalfPlane ModularGroup _root_.ModularForm TauCeti.ModularForm
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.EtaCharacter

/-- The cubic character `(ε²)⁻⁴` of `E₄ / η⁸` is `(ε²)⁸`, and not `(ε²)⁴`. -/
example : cubeRootJCharacter = etaMultiplierSqHom ^ (8 : ℤ) ∧
    cubeRootJCharacter ≠ etaMultiplierSqHom ^ (4 : ℤ) := by
  have hχ : cubeRootJCharacter = etaMultiplierSqHom ^ (-4 : ℤ) :=
    MonoidHom.ext fun γ ↦ Units.ext <| by
      rw [coe_cubeRootJCharacter, coe_etaMultiplierSqHom_zpow_apply,
        show (2 : ℤ) * -4 = -8 by norm_num, zpow_neg, zpow_ofNat]
  rw [hχ, etaMultiplierSqHom_zpow_eq_zpow_iff, Ne, etaMultiplierSqHom_zpow_eq_zpow_iff]
  decide

/-- From the transformation law of `E₄ / η⁸` with its cubic character, the division criterion
gives back that `E₄` is a weak form of weight `4` for `SL(2, ℤ)`. -/
example : IsWeakForm ⊤ 4 ⇑E₄ := by
  have hχ : cubeRootJCharacter = etaMultiplierSqHom ^ (-4 : ℤ) :=
    MonoidHom.ext fun γ ↦ Units.ext <| by
      rw [coe_cubeRootJCharacter, coe_etaMultiplierSqHom_zpow_apply,
        show (2 : ℤ) * -4 = -8 by norm_num, zpow_neg, zpow_ofNat]
  have hlaw (γ : SL(2, ℤ)) :
      cubeRootJ ∣[(0 : ℤ)] γ = ((etaMultiplierSqHom ^ (-4 : ℤ)) γ : ℂ) • cubeRootJ :=
    hχ ▸ cubeRootJ_slash_zero γ
  obtain ⟨C, hC⟩ := isWeakForm_cubeRootJ.exists_isBigO_exp 1
  rw [SlashAction.slash_one] at hC
  have h := isWeakForm_top_div_eta_zpow_iff.mpr ⟨mdifferentiable_cubeRootJ, hlaw, C, hC⟩
  convert h using 1
  · norm_num
  funext τ
  rw [cubeRootJ_apply, show (2 : ℤ) * -4 = -8 by norm_num, zpow_neg, div_inv_eq_mul,
    zpow_ofNat, div_mul_cancel₀ _ (pow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos))]

end TauCeti.Examples.EtaCharacter
