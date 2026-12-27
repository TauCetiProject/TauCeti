/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
import TauCeti.NumberTheory.ModularForms.LevelOne.CharacterParity

/-!
# Checks for the weight parity of a character of `SL(2, ℤ)`

* `η^{2k}` transforms in weight `k` with the character `(ε²)ᵏ`, where `ε` is the eta multiplier,
  and it vanishes nowhere. So the parity criterion gives `((ε²)ᵏ(T))⁶ = (-1)ᵏ`; for `k = 1` this
  is `(e^{π i / 6})⁶ = -1`.
* For the trivial character the criterion reads `1 = (-1)ᵏ`: a function of odd weight on which
  `-1` acts trivially vanishes.
-/

public section

open ModularGroup TauCeti.ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.Examples.CharacterParity

/-- The character `(ε²)ᵏ` of `η^{2k}` satisfies `((ε²)ᵏ(T))⁶ = (-1)ᵏ`. -/
example (k : ℤ) : ((etaMultiplierSqHom ^ k) T : ℂ) ^ 6 = (-1) ^ k := by
  refine apply_T_pow_six_eq_neg_one_zpow (f := fun τ : ℍ ↦ η τ ^ (2 * k)) ?_ fun h ↦ ?_
  · rw [eta_zpow_two_mul_slash, pow_apply, Units.val_zpow_eq_zpow_val, coe_etaMultiplierSqHom,
      zpow_mul]
    norm_cast
  · exact zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos)
      (congrFun h UpperHalfPlane.I)

/-- In weight `1`, the criterion for the character `ε²` of `η²` is `(e^{π i / 6})⁶ = -1`. -/
example : (Complex.exp (Real.pi * Complex.I / 6)) ^ 6 = -1 := by
  have h := apply_T_pow_six_eq_neg_one_zpow (k := 1) (χ := etaMultiplierSqHom)
    (f := fun τ : ℍ ↦ η τ ^ (2 * (1 : ℤ))) (by simp)
    fun h ↦ zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos)
      (congrFun h UpperHalfPlane.I)
  rwa [coe_etaMultiplierSqHom, etaMultiplier_T_sq, zpow_one] at h

/-- For the trivial character, an odd weight forces `f = 0`. -/
example {k : ℤ} (hk : Odd k) {f : ℍ → ℂ} (h : f ∣[k] (-1 : SL(2, ℤ)) = f) : f = 0 :=
  eq_zero_of_apply_T_pow_six_ne (χ := 1) (by simpa using h) (by norm_num [hk.neg_one_zpow])

end TauCeti.Examples.CharacterParity
