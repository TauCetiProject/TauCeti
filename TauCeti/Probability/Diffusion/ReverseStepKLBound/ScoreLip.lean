/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# The reverse-step score Lipschitz constant

`TauCeti.scoreLip` is the scalar constant for data of radius `R` and cumulative signal
level `a`. We prove its nonnegativity in `TauCeti.scoreLip_nonneg` and express it in the
signal and noise scales `√a` and `√(1 - a)` in `TauCeti.scoreLip_eq_reparameterized`.
The scale formula is the one used by `TauCeti.Probability.lipschitzWith_noisyScore_of_ae_norm_le`;
the scalar reparameterization uses `Real.sq_sqrt`.
-/

public section

namespace TauCeti

/-- The score Lipschitz constant for radius `R` at cumulative signal level `a`.
The two terms are the reciprocal noise variance and the radius correction minus that reciprocal. -/
noncomputable def scoreLip (R a : ℝ) : ℝ :=
  max (1 / (1 - a)) (a * R ^ 2 / (1 - a) ^ 2 - 1 / (1 - a))

/-- The scalar formula for the reverse-step score Lipschitz constant. -/
theorem scoreLip_eq_max (R a : ℝ) :
    scoreLip R a = max (1 / (1 - a)) (a * R ^ 2 / (1 - a) ^ 2 - 1 / (1 - a)) := by
  rfl

/-- The reverse-step score Lipschitz constant is nonnegative for all real `R` and `a`. -/
@[simp] theorem scoreLip_nonneg (R a : ℝ) : 0 ≤ scoreLip R a := by
  rw [scoreLip_eq_max]
  by_cases ha : a ≤ 1
  · have hnoise : 0 ≤ 1 - a := sub_nonneg.mpr ha
    exact (one_div_nonneg.mpr hnoise).trans (le_max_left _ _)
  · have hnoise : 1 - a ≤ 0 := sub_nonpos.mpr (le_of_not_ge ha)
    have hsignal : 0 ≤ a := zero_le_one.trans (le_of_not_ge ha)
    have hterm : 0 ≤ a * R ^ 2 / (1 - a) ^ 2 := by positivity
    exact (sub_nonneg.mpr ((one_div_nonpos.mpr hnoise).trans hterm)).trans (le_max_right _ _)

/-- For `a ≤ 1`, the reverse-step score Lipschitz constant is the score-based diffusion
constant at signal scale `√a` and noise scale `√(1 - a)`. -/
theorem scoreLip_eq_reparameterized (R : ℝ) {a : ℝ} (ha : a ≤ 1) :
    scoreLip R a =
      max (1 / (Real.sqrt (1 - a)) ^ 2)
        ((Real.sqrt a) ^ 2 * R ^ 2 / (Real.sqrt (1 - a)) ^ 4 -
          1 / (Real.sqrt (1 - a)) ^ 2) := by
  have hnoise : 0 ≤ 1 - a := sub_nonneg.mpr ha
  have hs : (Real.sqrt (1 - a)) ^ 2 = 1 - a := Real.sq_sqrt hnoise
  have hfour : (Real.sqrt (1 - a)) ^ 4 = (1 - a) ^ 2 := by grind
  rw [scoreLip_eq_max, hfour, hs]
  by_cases ha₀ : 0 ≤ a
  · rw [Real.sq_sqrt ha₀]
  · have hrecip : 0 ≤ 1 / (1 - a) := one_div_nonneg.mpr hnoise
    have hterm : a * R ^ 2 / (1 - a) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha₀) (sq_nonneg R)) (sq_nonneg _)
    have hleft : a * R ^ 2 / (1 - a) ^ 2 - 1 / (1 - a) ≤ 1 / (1 - a) :=
      ((sub_le_self _ hrecip).trans hterm).trans hrecip
    have hright : -(1 / (1 - a)) ≤ 1 / (1 - a) := (neg_nonpos.mpr hrecip).trans hrecip
    rw [max_eq_left hleft, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ha₀)]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_div, zero_sub,
      max_eq_left hright]

end TauCeti
