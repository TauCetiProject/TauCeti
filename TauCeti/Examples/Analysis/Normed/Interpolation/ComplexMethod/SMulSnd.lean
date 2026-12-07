/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.SMulSnd

/-!
# Checks for doubling the second endpoint norm of a complex interpolation couple

The couple `(ℂ, ℂ)` with the norm of the second endpoint doubled, `(refl ℂ ℂ).smulSnd c` for
the unit `c = 2`, has the interpolation norm `2 ^ θ |z|`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl_smulSnd`). At `θ = 1/4` and `z = 1` the
norm is `2 ^ (1/4)`, strictly smaller than the value `2 ^ (3/4)` that weighting the second
endpoint by `1 - θ` instead of `θ` would give.
-/

public section

open TauCeti CompatibleCouple ComplexMethodSpace

/-- Doubling the second endpoint norm of `(ℂ, ℂ)` gives the interpolation norm `2 ^ θ |z|`. -/
example {θ : ℝ} (u : ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).ComplexMethodSpace θ) :
    ‖u‖ = 2 ^ θ * ‖((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).sumSpaceEmbed (toSum u)‖ := by
  simpa using norm_refl_smulSnd (Units.mk0 (2 : ℂ) two_ne_zero) u

/-- At `θ = 1/4`, the element `1` of the couple `(ℂ, ℂ)` with doubled second endpoint norm has
interpolation norm `2 ^ (1/4)`. -/
example : ∃ u : ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).ComplexMethodSpace (1 / 4),
    ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).sumSpaceEmbed (toSum u) = 1 ∧
      ‖u‖ = 2 ^ (1 / 4 : ℝ) := by
  have hx : ((1 : ℂ), (2 : ℂ)) ∈ ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).inter := by
    simp [Units.smul_def]
  have hθ : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  refine ⟨ofInter (1 / 4) ⟨_, hx⟩, by simp [toSum_ofInter hθ], ?_⟩
  rw [norm_refl_smulSnd, toSum_ofInter hθ]
  simp

/-- The value `2 ^ (1/4)` differs from `2 ^ (3/4)`, which would weight the second endpoint by
`1 - θ`. -/
example : (2 : ℝ) ^ (1 / 4 : ℝ) < 2 ^ (3 / 4 : ℝ) :=
  Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
