/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import TauCeti.Analysis.InnerProductSpace.Orthonormal.WeakSpace
import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology

/-!
# Rank-one projections in the strong and weak operator topologies

The projections `rankOne 𝕜 (v i) (v i)` associated to an orthonormal family `v` converge
strongly to zero by `Orthonormal.tendsto_inner_cofinite`. The continuous map
`ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM` gives weak operator convergence.
Each projection has operator norm one, so for infinite families there is no convergence to
zero in operator norm.

* `Orthonormal.tendsto_toPointwiseConvergenceCLM_rankOne_self_cofinite`: strong operator
  convergence.
* `Orthonormal.tendsto_ofCLM_rankOne_self_cofinite`: weak operator convergence.
* `InnerProductSpace.not_tendsto_rankOne_self_of_norm_eq_one`: failure of operator norm
  convergence to zero, using `Orthonormal.norm_eq_one` for this family.

For sequences, `Nat.cofinite_eq_atTop` turns these into convergence statements along `atTop`.
-/

public section

open Filter InnerProductSpace
open ContinuousLinearMapWOT (ofCLM ofCLM_zero tendsto_ofCLM_of_tendsto_toPointwiseConvergenceCLM)
open scoped Topology

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {v : ι → E}

/-- The rank-one projections onto the vectors of an orthonormal family `v` converge to zero
along `cofinite` in the strong operator topology. -/
theorem Orthonormal.tendsto_toPointwiseConvergenceCLM_rankOne_self_cofinite
    (hv : Orthonormal 𝕜 v) :
    Tendsto (fun i ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (rankOne 𝕜 (v i) (v i)))
      cofinite (𝓝 0) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun x ↦ ?_
  have h : Tendsto (fun i ↦ ‖inner 𝕜 (v i) x‖) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (hv.tendsto_inner_cofinite x)
  have hEval : Tendsto (fun i ↦ rankOne 𝕜 (v i) (v i) x) cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [rankOne_apply, norm_smul, hv.norm_eq_one, mul_one] using h
  simp only [ContinuousLinearMap.toPointwiseConvergenceCLM_apply, zero_apply]
  exact hEval

/-- The rank-one projections onto the vectors of an orthonormal family `v` converge to zero
along `cofinite` in the weak operator topology. -/
theorem Orthonormal.tendsto_ofCLM_rankOne_self_cofinite
    (hv : Orthonormal 𝕜 v) :
    Tendsto (fun i ↦ ofCLM (rankOne 𝕜 (v i) (v i))) cofinite (𝓝 0) := by
  have h : Tendsto (fun i ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
      (rankOne 𝕜 (v i) (v i))) cofinite
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E 0)) := by
    simpa only [map_zero] using hv.tendsto_toPointwiseConvergenceCLM_rankOne_self_cofinite
  simpa only [ofCLM_zero] using tendsto_ofCLM_of_tendsto_toPointwiseConvergenceCLM h

/-- The rank-one projections associated to unit vectors `v` do not converge to zero in
operator norm along a nontrivial filter `l`: each projection has norm one. -/
theorem InnerProductSpace.not_tendsto_rankOne_self_of_norm_eq_one
    {l : Filter ι} [l.NeBot] (hv : ∀ i, ‖v i‖ = 1) :
    ¬ Tendsto (fun i ↦ rankOne 𝕜 (v i) (v i)) l (𝓝 0) := by
  intro h
  have hOne (i : ι) : ‖rankOne 𝕜 (v i) (v i)‖ = 1 := by
    simp only [norm_rankOne, hv, mul_one]
  have hZero : Tendsto (fun _ : ι ↦ (1 : ℝ)) l (𝓝 0) := by
    simpa only [hOne] using tendsto_zero_iff_norm_tendsto_zero.1 h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hZero)
