/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Kelvin–Stuart vortices

The stream function of a periodic row of vortices grows like the absolute vertical
coordinate plus a constant. The limit holds along every approach to either end of
the strip, even when the horizontal coordinate varies without a limit.
-/

public section

open Filter Real
open scoped Topology

namespace TauCeti

/-- Planar lift of the Kelvin–Stuart stream function with period `2π` in the first
coordinate. The denominator normalizes the Liouville equation for `ε² < 1`. -/
noncomputable def kelvinStuart (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  log ((cosh (p 1) + ε * cos (p 0)) / √(1 - ε ^ 2))

/-- The far-field intercept of the Kelvin–Stuart stream function is independent of
the horizontal coordinate and the sign of the vertical coordinate. -/
theorem tendsto_kelvinStuart_sub_abs {ε : ℝ} (hε : ε ^ 2 < 1)
    {α : Type*} {l : Filter α} {p : α → EuclideanSpace ℝ (Fin 2)}
    (hp : Tendsto (fun i => |p i 1|) l atTop) :
    Tendsto (fun i => kelvinStuart ε (p i) - |p i 1|) l
      (𝓝 (log (1 / (2 * √(1 - ε ^ 2))))) := by
  have he : Tendsto (fun i => exp (-|p i 1|)) l (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hp
  have hc : Tendsto (fun i => cos (p i 0) * exp (-|p i 1|)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using he.neg) he ?_ ?_
    · intro i
      simpa using mul_le_mul_of_nonneg_right (neg_one_le_cos (p i 0))
        (exp_pos (-|p i 1|)).le
    · intro i
      simpa using mul_le_mul_of_nonneg_right (cos_le_one (p i 0))
        (exp_pos (-|p i 1|)).le
  have hn := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero
    (sqrt_pos.2 (sub_pos.mpr hε)).ne')
  let f := fun i => ((cosh (p i 1) + ε * cos (p i 0)) / √(1 - ε ^ 2)) * exp (-|p i 1|)
  have hf : Tendsto f l (𝓝 (1 / (2 * √(1 - ε ^ 2)))) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (he.mul he)).div_const 2).add
      (hc.const_mul ε)
    simp only [mul_zero, add_zero] at h
    rw [← div_div]
    refine (h.div_const √(1 - ε ^ 2)).congr fun i => ?_
    dsimp [f]
    rw [← cosh_abs (p i 1), cosh_eq, div_mul_eq_mul_div, add_mul, div_mul_eq_mul_div,
      add_mul, ← exp_add |p i 1|, add_neg_cancel, exp_zero, mul_assoc ε]
  refine (hf.log hn).congr' ?_
  filter_upwards [hf.eventually_ne hn] with i hi
  unfold f at hi ⊢
  rw [log_mul (left_ne_zero_of_mul hi) (exp_pos _).ne', log_exp, sub_eq_add_neg]
  rfl

end TauCeti
