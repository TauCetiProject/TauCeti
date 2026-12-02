/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Rescale

/-!
# Checks for interpolation of a rescaled couple

We test the rescaling theorems of `TauCeti.Analysis.Normed.Interpolation.Rescale` on the couple
`(ℂ, 2 ℂ) = (refl ℂ ℂ).rescale one_ne_zero two_ne_zero`: both endpoints are `ℂ`, and the norm of
the second is twice the modulus. Its `K`-functional at `1` is `min 1 (2 t)`, for instance `1 / 2`
at `t = 1 / 4`, and `1` belongs to `[ℂ, 2 ℂ]_{1/4}` with norm `2 ^ (1 / 4)`. The exponent is the
weight `1 / 4` of the second endpoint, not `3 / 4`. For the real method at `θ = 1 / 2`, `q = ∞`
the norm of `1` is `√2`.
-/

public section

open TauCeti CompatibleCouple
open scoped ENNReal

/-- The `K`-functional of `(ℂ, 2 ℂ)` at `1` is `min 1 (2 t)`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    ((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).kFunctional t
      (((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).fstToSum 1) = min 1 (t * 2) := by
  have h : (refl ℂ ℂ).rescaleSumEquiv one_ne_zero two_ne_zero ((refl ℂ ℂ).fstToSum 1) =
      ((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).fstToSum 1 := by simp
  rw [← h, kFunctional_rescale _ _ _ ht, kFunctional_refl (by positivity),
    ← norm_refl_sumSpaceEmbed]
  simp

/-- At `t = 1 / 4` the `K`-functional of `(ℂ, 2 ℂ)` at `1` is `1 / 2`. -/
example :
    ((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).kFunctional (1 / 4)
      (((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).fstToSum 1) = 1 / 2 := by
  have h : (refl ℂ ℂ).rescaleSumEquiv one_ne_zero two_ne_zero ((refl ℂ ℂ).fstToSum 1) =
      ((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).fstToSum 1 := by simp
  rw [← h, kFunctional_rescale _ _ _ (by norm_num), kFunctional_refl (by positivity),
    ← norm_refl_sumSpaceEmbed]
  norm_num

/-- `1` lies in `[ℂ, 2 ℂ]_{1/4}` with norm `2 ^ (1 / 4)`. -/
example : ∃ u : ((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).ComplexMethodSpace (1 / 4),
    ((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).sumSpaceEmbed (ComplexMethodSpace.toSum u) = 1 ∧
      ‖u‖ = 2 ^ (1 / 4 : ℝ) := by
  have hx : ((1 : ℂ), (2 : ℂ)) ∈ ((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).inter := by simp
  have hθ : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  refine ⟨ComplexMethodSpace.ofInter (1 / 4) ⟨_, hx⟩, ?_, ?_⟩ <;>
    simp [ComplexMethodSpace.norm_rescale_refl, ComplexMethodSpace.toSum_ofInter hθ]

/-- The interpolation norm `2 ^ (1 / 4)` differs from `2 ^ (3 / 4)`, which the weights of the
endpoints exchanged would give. -/
example : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 2 ^ (3 / 4 : ℝ) :=
  (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)).ne

/-- In the real method with `θ = 1 / 2` and `q = ∞`, the norm of `1` in `(ℂ, 2 ℂ)` is `√2`. -/
example :
    ((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).kMethodENorm (1 / 2) ∞
      (((refl ℂ ℂ).rescale one_ne_zero two_ne_zero).fstToSum 1) =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [kMethodENorm_rescale_refl, kMethodConst_top (by norm_num), ← Real.sqrt_eq_rpow]
  simp
