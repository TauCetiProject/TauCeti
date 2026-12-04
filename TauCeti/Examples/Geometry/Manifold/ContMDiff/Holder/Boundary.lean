/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp
public import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Instances.Icc

/-!
# The Hölder class at a boundary point

On `Set.Icc (0 : ℝ) 1` with its half-space model `𝓡∂ 1`, the map `x ↦ x^{1/2}` is `C^{0,1/2}`
(`Examples.contMDiffHolder_sqrt_Icc`) and not `C^{0,β}` for `β > 1/2`
(`Examples.not_contMDiffHolderAt_sqrt_Icc_zero`): at the boundary point `0` the quotient
`t^{1/2} / t^β` is unbounded as `t → 0⁺`. The map is smooth on `(0, 1]`, so a definition testing
only interior points would accept it in every class `C^{k,β}`; `ContMDiffHolderAt` tests the
relative ball `range (𝓡∂ 1) ∩ ball 0 r` of the half-space model, which contains the boundary.
-/

public section

open Set Filter
open scoped Manifold NNReal Topology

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
  have hβ' : (1 / 2 : ℝ) < β := by exact_mod_cast hβ
  -- the quotient `t^{1/2} / t^β = t^{-(β - 1/2)}` tends to infinity as `t → 0⁺`
  have hlim := (tendsto_rpow_neg_nhdsGT_zero (y := -(β - 1 / 2)) (by linarith)).eventually_gt_atTop
    (C : ℝ)
  obtain ⟨t, htC, ht0, htr⟩ := (hlim.and (Ioo_mem_nhdsGT (lt_min hr one_pos))).exists
  set w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ t
  have hw0 : w 0 = t := by simp [w]
  have hwn : ‖w‖ = t := by simp [w, EuclideanSpace.norm_eq, ht0.le]
  have hws : w ∈ range (𝓡∂ 1) ∩ Metric.ball (extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) ⊥) r := by
    refine ⟨?_, ?_⟩
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact ht0.le
    · rw [extChartAt_Icc_bot, Metric.mem_ball, dist_zero_right, hwn]
      exact htr.trans_le (min_le_left _ _)
  have hzs : extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) ⊥ ∈
      range (𝓡∂ 1) ∩ Metric.ball (extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) ⊥) r :=
    ⟨extChartAt_target_subset_range _ (mem_extChartAt_target _), Metric.mem_ball_self hr⟩
  have hd := hH.dist_le hws hzs
  have hsymm (v : EuclideanSpace ℝ (Fin 1))
      (hv : v ∈ range (𝓡∂ 1) ∩ Metric.ball (extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) ⊥) r) :
      ((extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1)).symm v : ℝ) = v 0 := by
    rw [subtypeVal_extChartAt_Icc_symm _ (hdom hv).1]
    simp
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq] at hd
  rw [hsymm w hws, hsymm _ hzs, extChartAt_Icc_bot, hw0, dist_zero_right, hwn] at hd
  simp only [PiLp.zero_apply, Real.sqrt_zero, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg t)] at hd
  -- `√t ≤ C t^β` contradicts `t^{-(β - 1/2)} > C`
  have htβ : 0 < t ^ (β : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hsplit : √t = t ^ (β : ℝ) * t ^ (-(β - 1 / 2 : ℝ)) := by
    rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]
    ring_nf
  have : (C : ℝ) * t ^ (β : ℝ) < √t := by
    rw [hsplit, mul_comm]
    exact mul_lt_mul_of_pos_left htC htβ
  linarith

end TauCeti.Examples
