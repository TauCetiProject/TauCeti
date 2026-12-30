/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-!
# Kelvin–Stuart vortices

The stream function of a periodic row of vortices grows like the absolute vertical
coordinate plus a constant. The limit holds along every approach to either end of
the strip, even when the horizontal coordinate varies without a limit.

For `ε² < 1`, differentiating the stream function gives a velocity field whose
squared speed is at most `1 / (1 - ε²)` everywhere on the plane.
-/

public section

open Filter Real
open scoped Topology

namespace Real

/-- Planar lift of the Kelvin–Stuart stream function with period `2π` in the first
coordinate. The denominator normalizes the Liouville equation for `ε² < 1`. -/
noncomputable def kelvinStuart (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  log ((cosh (p 1) + ε * cos (p 0)) / √(1 - ε ^ 2))

/-- The Kelvin–Stuart stream function is the logarithm of its normalized argument. -/
theorem kelvinStuart_def (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    kelvinStuart ε p = log ((cosh (p 1) + ε * cos (p 0)) / √(1 - ε ^ 2)) := (rfl)

end Real

namespace TauCeti

/-- The far-field intercept of the Kelvin–Stuart stream function is independent of
the horizontal coordinate and the sign of the vertical coordinate. -/
theorem tendsto_kelvinStuart_sub_abs {ε : ℝ} (hε : ε ^ 2 < 1)
    {α : Type*} {l : Filter α} {p : α → EuclideanSpace ℝ (Fin 2)}
    (hp : Tendsto (fun i => |p i 1|) l atTop) :
    Tendsto (fun i => kelvinStuart ε (p i) - |p i 1|) l
      (𝓝 (log (1 / (2 * √(1 - ε ^ 2))))) := by
  have he : Tendsto (fun i => exp (-|p i 1|)) l (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hp
  have hc : Tendsto (fun i => cos (p i 0) * exp (-|p i 1|)) l (𝓝 0) :=
    isBoundedUnder_le_mul_tendsto_zero (f := fun i => cos (p i 0))
      (isBoundedUnder_of ⟨1, fun i => abs_cos_le_one (p i 0)⟩) he
  have hn := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero
    (sqrt_pos.2 (sub_pos.mpr hε)).ne')
  have hf : Tendsto
      (fun i => ((cosh (p i 1) + ε * cos (p i 0)) / √(1 - ε ^ 2)) * exp (-|p i 1|)) l
      (𝓝 (1 / (2 * √(1 - ε ^ 2)))) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (he.mul he)).div_const 2).add
      (hc.const_mul ε)
    simp only [mul_zero, add_zero] at h
    rw [← div_div]
    refine (h.div_const √(1 - ε ^ 2)).congr fun i => ?_
    have hexp : exp |p i 1| * exp (-|p i 1|) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [← cosh_abs (p i 1), cosh_eq]
    simp only [hexp, div_mul_eq_mul_div, add_mul, mul_assoc]
  refine (hf.log hn).congr' ?_
  filter_upwards [hf.eventually_ne hn] with i hi
  rw [kelvinStuart_def, log_mul (left_ne_zero_of_mul hi) (exp_pos _).ne', log_exp, ← sub_eq_add_neg]

/-- The steady velocity components of the Kelvin–Stuart row, in the convention
`(∂y ψ, -∂x ψ)`. The normalization factor cancels from both derivatives. -/
theorem kelvinStuart_velocity {ε : ℝ} (hε : ε ^ 2 < 1) (x y : ℝ) :
    deriv (fun t => kelvinStuart ε !₂[x, t]) y = sinh y / (cosh y + ε * cos x) ∧
    -deriv (fun t => kelvinStuart ε !₂[t, y]) x = ε * sin x / (cosh y + ε * cos x) := by
  have hs := (sqrt_pos.2 (sub_pos.mpr hε)).ne'
  have hd : 0 < cosh y + ε * cos x := by
    have h : |ε * cos x| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans_lt
        (by nlinarith [sq_abs ε])
    linarith [neg_le_abs (ε * cos x), one_le_cosh y]
  have hn := div_ne_zero hd.ne' hs
  change deriv (fun t => log ((cosh t + ε * cos x) / √(1 - ε ^ 2))) y = _ ∧
    -deriv (fun t => log ((cosh y + ε * cos t) / √(1 - ε ^ 2))) x = _
  constructor
  · rw [((((hasDerivAt_cosh y).add_const (ε * cos x)).div_const √(1 - ε ^ 2)).log hn).deriv]
    field_simp
  · rw [(((((hasDerivAt_cos x).const_mul ε).const_add (cosh y)).div_const
        √(1 - ε ^ 2)).log hn).deriv]
    field_simp

/-- A uniform bound on the squared speed of the Kelvin–Stuart flow. -/
theorem kelvinStuart_speed_sq_le (ε x y : ℝ) :
    (1 - ε ^ 2) * ((deriv (fun t => kelvinStuart ε !₂[x, t]) y) ^ 2 +
      (-deriv (fun t => kelvinStuart ε !₂[t, y]) x) ^ 2) ≤ 1 := by
  by_cases hε : ε ^ 2 < 1
  · obtain ⟨hu, hv⟩ := kelvinStuart_velocity hε x y
    rw [hu, hv, div_pow, div_pow, ← add_div, ← mul_div_assoc]
    by_cases hd : cosh y + ε * cos x = 0
    · simp [hd]
    rw [div_le_iff₀ (sq_pos_of_ne_zero hd), one_mul]
    have h := add_nonneg (sq_nonneg (ε * cosh y + cos x))
      (sq_nonneg ((1 - ε ^ 2) * sin x))
    linear_combination h - (1 - ε ^ 2) * cosh_sq_sub_sinh_sq y +
      (1 - ε ^ 2) * sin_sq_add_cos_sq x
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hε))
      (by positivity)).trans zero_le_one

end TauCeti
