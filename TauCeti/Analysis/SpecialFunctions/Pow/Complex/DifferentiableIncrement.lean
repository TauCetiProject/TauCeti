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
# Increments of differentiable functions against complex powers

For `w ≠ 0` near `0` the principal power `w ^ s` has size comparable to `‖w‖ ^ Re s`, on every side
of the branch cut. So the increment `f z - f z₀` of a function differentiable at `z₀` is small
against `(z - z₀) ^ s` as `z → z₀` whenever `Re s < 1`
(`DifferentiableAt.tendsto_sub_div_sub_cpow`).
-/

public section

open Filter Asymptotics
open scoped Topology

/-- The increment of a function differentiable at `z₀` is small against `(z - z₀) ^ s` as `z → z₀`
when `Re s < 1`: it is `O(‖z - z₀‖)`, while `‖(z - z₀) ^ s‖` is comparable to
`‖z - z₀‖ ^ Re s` for `z ≠ z₀`. At `z = z₀` the quotient is `0`. -/
theorem DifferentiableAt.tendsto_sub_div_sub_cpow {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableAt ℂ f z₀) {s : ℂ} (hs : s.re < 1) :
    Tendsto (fun z => (f z - f z₀) / (z - z₀) ^ s) (𝓝 z₀) (𝓝 0) := by
  rw [← nhdsNE_sup_pure, tendsto_sup]
  refine ⟨?_, by simpa using tendsto_pure_nhds (fun z => (f z - f z₀) / (z - z₀) ^ s) z₀⟩
  have hO : (fun z => f z - f z₀) =O[𝓝[≠] z₀] fun z => z - z₀ :=
    hf.isBigO_sub.mono nhdsWithin_le_nhds
  have hΘ := (Complex.isTheta_cpow_const_rpow (l := 𝓝[≠] z₀) (f := fun z => z - z₀)
    (b := s) fun _ _ => eventually_mem_nhdsWithin.mono fun _ => sub_ne_zero.mpr).inv
  have hpos : 0 < 1 - s.re := sub_pos.mpr hs
  refine ((hO.norm_right.mul hΘ.isBigO).congr_left fun z => (div_eq_mul_inv _ _).symm)
    |>.trans_tendsto ?_
  have hn : Tendsto (fun z : ℂ => ‖z - z₀‖) (𝓝[≠] z₀) (𝓝 0) :=
    (tendsto_norm_sub_self z₀).mono_left nhdsWithin_le_nhds
  have h₀ : Tendsto (fun z : ℂ => ‖z - z₀‖ ^ (1 - s.re)) (𝓝[≠] z₀) (𝓝 0) := by
    simpa [Real.zero_rpow hpos.ne'] using hn.rpow_const (Or.inr hpos.le)
  refine h₀.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Real.rpow_sub (norm_sub_pos_iff.mpr hz), Real.rpow_one, div_eq_mul_inv]
