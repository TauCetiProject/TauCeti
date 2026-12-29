/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Complex powers at the tip of the slit plane

On the slit plane the principal power `w ^ s` has size `‖w‖ ^ Re s`, so a function differentiable
at `0` changes by `o(w ^ s)` as `w → 0` inside the slit plane whenever `Re s < 1`
(`DifferentiableAt.tendsto_sub_div_cpow_nhdsWithin_slitPlane`).
-/

public section

open Filter Asymptotics
open scoped Topology

/-- Near `w = 0` in the slit plane, the increment of a function differentiable at `0` is small
against `w ^ s` when `Re s < 1`: it is `O(‖w‖)`, while `‖w ^ s‖` is comparable to `‖w‖ ^ Re s`. -/
theorem DifferentiableAt.tendsto_sub_div_cpow_nhdsWithin_slitPlane {f : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) {s : ℂ} (hs : s.re < 1) :
    Tendsto (fun w => (f w - f 0) / w ^ s) (𝓝[Complex.slitPlane] 0) (𝓝 0) := by
  have hO : (fun w => f w - f 0) =O[𝓝[Complex.slitPlane] 0] fun w => w := by
    simpa using hf.isBigO_sub.mono nhdsWithin_le_nhds
  have hΘ := (Complex.isTheta_cpow_const_rpow (l := 𝓝[Complex.slitPlane] 0) (f := fun w => w)
    (b := s) fun _ _ => eventually_mem_nhdsWithin.mono fun _ => Complex.slitPlane_ne_zero).inv
  have hpos : 0 < 1 - s.re := sub_pos.mpr hs
  refine ((hO.norm_right.mul hΘ.isBigO).congr_left fun w => (div_eq_mul_inv _ _).symm)
    |>.trans_tendsto ?_
  have hn : Tendsto (fun w : ℂ => ‖w‖) (𝓝[Complex.slitPlane] 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have h₀ : Tendsto (fun w : ℂ => ‖w‖ ^ (1 - s.re)) (𝓝[Complex.slitPlane] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hpos.ne'] using hn.rpow_const (Or.inr hpos.le)
  refine h₀.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Real.rpow_sub (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hw)), Real.rpow_one,
    div_eq_mul_inv]
