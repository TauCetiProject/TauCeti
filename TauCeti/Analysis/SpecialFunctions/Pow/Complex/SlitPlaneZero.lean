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

Functions with a branch cut along `[1, ∞)`, written on the cut plane `{z | 1 - z ∈ slitPlane}`,
are studied near `z = 1` through `w = 1 - z`, which maps the cut-plane neighbourhood of `1` to the
slit-plane neighbourhood of `0` (`Complex.tendsto_one_sub_nhdsWithin_setOf_one_sub_mem_slitPlane`).
The real limit `x → 1⁻` takes place inside that cut-plane neighbourhood
(`Complex.tendsto_ofReal_nhdsLT_one`), so limits along it specialise to real ones.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Complex

/-- The map `z ↦ 1 - z` sends the neighbourhood of `1` in the cut plane `1 - z ∈ slitPlane` to the
neighbourhood of `0` in the slit plane. -/
theorem tendsto_one_sub_nhdsWithin_setOf_one_sub_mem_slitPlane :
    Tendsto (fun z : ℂ => 1 - z) (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝[slitPlane] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, self_mem_nhdsWithin⟩
  have h₁ : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 (1 - 1)) := (continuous_sub_left 1).tendsto 1
  rw [sub_self] at h₁
  exact h₁.mono_left nhdsWithin_le_nhds

/-- The real limit `x → 1⁻` takes place in the cut plane `1 - z ∈ slitPlane`. -/
theorem tendsto_ofReal_nhdsLT_one :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝[{z | 1 - z ∈ slitPlane}] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    show (1 : ℂ) - x ∈ slitPlane
    rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
    exact sub_pos.mpr hx

end Complex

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
