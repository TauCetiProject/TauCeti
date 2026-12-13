/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp.Basic
public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Instances.Icc

/-!
# The Hölder class at a boundary point

On `Set.Icc (0 : ℝ) 1` with its half-space model `𝓡∂ 1`, the map `x ↦ x^{1/2}` is `C^{0,1/2}`
(`Examples.contMDiffHolder_sqrt_Icc`) and not `C^{0,β}` for `β > 1/2`
(`Examples.not_contMDiffHolderAt_sqrt_Icc_zero`): at the boundary point `0` the quotient
`t^{1/2} / t^β` is unbounded as `t → 0⁺`. The map is smooth on `(0, 1]`, so a definition testing
only interior points would accept it in every class `C^{k,β}` with `β ≤ 1`; `ContMDiffHolderAt`
tests the relative ball `range (𝓡∂ 1) ∩ ball 0 r` of the half-space model, which contains the
boundary.
-/

public section

open Set
open scoped Manifold NNReal

namespace TauCeti.Examples

/-- The square root is `C^{0,1/2}` as a map `ℝ → ℝ`. -/
theorem contMDiffHolder_sqrt : ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 0 (1 / 2) Real.sqrt :=
  Real.holderWith_sqrt.contMDiffHolder_zero Real.continuous_sqrt

/-- On `Icc 0 1` with the half-space model, `x ↦ x^{1/2}` is `C^{0,1/2}`. -/
theorem contMDiffHolder_sqrt_Icc :
    ContMDiffHolder (𝓡∂ 1) 𝓘(ℝ) 0 (1 / 2) fun x : Icc (0 : ℝ) 1 ↦ √(x : ℝ) :=
  contMDiffHolder_sqrt.comp_of_order_zero_of_contMDiff_right contMDiff_subtypeVal_Icc

/-- On `Icc 0 1` with the half-space model, `x ↦ x^{1/2}` is not `C^{0,β}` at the
boundary point `0` for `β > 1/2`. -/
theorem not_contMDiffHolderAt_sqrt_Icc_zero {β : ℝ≥0} (hβ : 1 / 2 < β) :
    ¬ ContMDiffHolderAt (𝓡∂ 1) 𝓘(ℝ) 0 β (fun x : Icc (0 : ℝ) 1 ↦ √(x : ℝ)) ⊥ := by
  intro h
  obtain ⟨-, r, hr, C, hdom, -, hH⟩ := contMDiffHolderAt_iff.1 h
  rw [holderOnWith_iteratedFDerivWithin_zero_iff] at hH
  set s := range (𝓡∂ 1) ∩ Metric.ball (extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) ⊥) r
  have hsymm (v : EuclideanSpace ℝ (Fin 1)) (hv : v ∈ s) :
      ((extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1)).symm v : ℝ) = v 0 := by
    rw [subtypeVal_extChartAt_Icc_symm _ (hdom hv).1]
    simp
  have hzs : extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) ⊥ ∈ s :=
    ⟨extChartAt_target_subset_range _ (mem_extChartAt_target _), Metric.mem_ball_self hr⟩
  -- against the boundary point, the Hölder bound reads `t ^ (1/2) ≤ C t ^ β` on `(0, r / 2]`
  refine (not_le.2 (show (1 / 2 : ℝ) < β by exact_mod_cast hβ))
    (le_of_forall_mem_Ioc_rpow_le_mul_rpow (C := C) (half_pos hr) fun t ht ↦ ?_)
  set w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ t
  have hwn : ‖w‖ = t := by simp [w, EuclideanSpace.norm_eq, ht.1.le]
  have hws : w ∈ s := by
    refine ⟨?_, ?_⟩
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact ht.1.le
    · rw [extChartAt_Icc_bot, Metric.mem_ball, dist_zero_right, hwn]
      linarith [ht.2]
  have hd := hH.dist_le hws hzs
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq, hsymm w hws, hsymm _ hzs] at hd
  rw [extChartAt_Icc_bot, dist_zero_right, hwn] at hd
  rw [← Real.sqrt_eq_rpow]
  simpa [w, abs_of_nonneg (Real.sqrt_nonneg t)] using hd

end TauCeti.Examples
