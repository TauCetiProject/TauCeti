/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Sequences

/-!
# Compactness of the group of linear isometries

The linear isometries of a finite-dimensional normed space over `ℝ` or `ℂ` form a compact set
of continuous linear maps: they lie in the closed unit ball of the operator norm, which is compact,
and a limit of linear isometries preserves norms, hence is again a linear isometry. So every
sequence of linear isometries has a subsequence converging in operator norm to a linear isometry
(`LinearIsometryEquiv.exists_tendsto_subseq`).

## Main results

* `LinearIsometryEquiv.exists_tendsto_subseq`: sequential compactness of the orthogonal group.
-/

public section

open Filter Metric Topology

namespace LinearIsometryEquiv

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **The orthogonal group is compact.** Every sequence of linear isometries of a
finite-dimensional normed space over `ℝ` or `ℂ` has a subsequence converging in operator norm to
a linear isometry. -/
theorem exists_tendsto_subseq (e : ℕ → E ≃ₗᵢ[𝕜] E) :
    ∃ (f : E ≃ₗᵢ[𝕜] E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ (e (φ j) : E →L[𝕜] E)) atTop (𝓝 (f : E →L[𝕜] E)) := by
  have hmem (j : ℕ) : (e j : E →L[𝕜] E) ∈ closedBall (0 : E →L[𝕜] E) 1 := by
    rw [mem_closedBall_zero_iff]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have := FiniteDimensional.proper_rclike 𝕜 (E →L[𝕜] E)
  obtain ⟨T, -, φ, hφ, hT⟩ := (isCompact_closedBall (0 : E →L[𝕜] E) 1).tendsto_subseq hmem
  have hnorm (x : E) : ‖T x‖ = ‖x‖ := by
    have h : Tendsto (fun j ↦ ‖(e (φ j) : E →L[𝕜] E) x‖) atTop (𝓝 ‖T x‖) :=
      ((ContinuousLinearMap.apply 𝕜 E x).continuous.tendsto T |>.comp hT).norm
    simp only [ContinuousLinearEquiv.coe_coe, coe_toContinuousLinearEquiv, norm_map] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let li : E →ₗᵢ[𝕜] E := ⟨T.toLinearMap, hnorm⟩
  refine ⟨li.toLinearIsometryEquiv rfl, φ, hφ, ?_⟩
  have hf : ((li.toLinearIsometryEquiv rfl : E ≃ₗᵢ[𝕜] E) : E →L[𝕜] E) = T := by
    ext x
    rfl
  rw [hf]
  exact hT

end LinearIsometryEquiv
