/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.PropagatorFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Checks for evolution families

Examples for evolution families and their growth bounds
(`TauCeti.ExponentialIntegrators.IsEvolutionFamily`,
`TauCeti.ExponentialIntegrators.HasGrowthBound`).

* **The composition law is a genuine condition.** The family `U t s = (t - s + 1) • 1` has
  `U t t = 1` and is continuous, but it is not an evolution family on a nontrivial space: at
  `s = 0`, `r = 1`, `t = 2` the composite is `4 • 1`, not `3 • 1`
  (`TauCeti.Examples.ExponentialIntegrators.not_isEvolutionFamily_sub_add_one_smul_one`).
* **A growth bound need not see the norm of the linear part.** For `K ≥ 0` the family
  `exp ((t - s) • (-K) • 1)` has the growth bound `(1, 0)`, while on a nontrivial space
  `‖(-K) • 1‖ = K` can be arbitrarily large
  (`TauCeti.Examples.ExponentialIntegrators.hasGrowthBound_exp_smul_neg_smul_one`).
* **A scalar family with a large oscillating coefficient.** For
  `p t = -20 (1 + sin (5 t)) + 1 / 2` we have `p ≤ 1 / 2`, so the scalar family
  `exp (∫ r in s..t, p r) • 1` has the growth bound `(1, 1 / 2)`, although `|p|` reaches `39.5`
  (`TauCeti.Examples.ExponentialIntegrators.hasGrowthBound_exp_integral_oscillating`).
-/

public section

open NormedSpace

noncomputable section

namespace TauCeti.Examples.ExponentialIntegrators

open TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The family `U t s = (t - s + 1) • 1` is not an evolution family on a nontrivial space,
although `U t t = 1` and it is continuous: the composition law fails at `s = 0`, `r = 1`,
`t = 2`. -/
theorem not_isEvolutionFamily_sub_add_one_smul_one [Nontrivial E] :
    ¬ IsEvolutionFamily fun t s ↦ (t - s + 1) • (1 : E →L[ℝ] E) := by
  intro hU
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := congrArg (fun T : E →L[ℝ] E ↦ T v) (hU.comp 0 1 2 zero_le_one one_le_two)
  norm_num [smul_apply, smul_smul] at h
  -- `h : 4 • v = 3 • v`, which forces `v = 0`.
  have h' : (1 : ℝ) • v = 0 := by
    rw [show (1 : ℝ) = 4 - 3 by norm_num, sub_smul, h, sub_self]
  exact hv (by simpa using h')

/-- For `K ≥ 0` the family `exp ((t - s) • (-K) • 1)` has the growth bound `(1, 0)`, for every
value of the scalar parameter `K`. -/
theorem hasGrowthBound_exp_smul_neg_smul_one {K : ℝ} (hK : 0 ≤ K) :
    HasGrowthBound (fun t s ↦ exp ((t - s) • (-K) • (1 : E →L[ℝ] E))) 1 0 := by
  refine hasGrowthBound_iff.2 fun s t hst ↦ ?_
  have hexp : exp ((t - s) • (-K) • (1 : E →L[ℝ] E)) = Real.exp ((t - s) * -K) • 1 := by
    rw [smul_smul, ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
  have hone : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  rw [hexp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, Real.exp_zero,
    mul_one]
  have hle : Real.exp ((t - s) * -K) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hst) (neg_nonpos.2 hK))
  exact (mul_le_of_le_one_right (Real.exp_pos _).le hone).trans hle

/-- The scalar family of the oscillating coefficient `p t = -20 (1 + sin (5 t)) + 1 / 2`, which
reaches `-39.5`, has the growth bound `(1, 1 / 2)`. -/
theorem hasGrowthBound_exp_integral_oscillating :
    HasGrowthBound (fun t s ↦ Real.exp (∫ r in s..t, (-20 * (1 + Real.sin (5 * r)) + 1 / 2)) •
      (1 : E →L[ℝ] E)) 1 (1 / 2) :=
  hasGrowthBound_exp_integral_smul_one (by fun_prop : Continuous _).locallyIntegrable
    fun r ↦ by nlinarith [Real.neg_one_le_sin (5 * r)]

end TauCeti.Examples.ExponentialIntegrators
