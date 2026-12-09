/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local convergence of superlinear iterations

For a self-map `g` of a seminormed additive group, the estimate
`g x - x⋆ = o(x - x⋆)` as `x → x⋆` gives a ball about `x⋆` in which every orbit stays,
converges to `x⋆`, and does so superlinearly.

## Main result

* `TauCeti.exists_forall_iterate_mem_ball_of_isLittleO`: local convergence and superlinear
  convergence of the iterates of an arbitrary map satisfying the little-o estimate.
-/

public section

open Filter Metric Asymptotics Topology

namespace TauCeti

section Iterate

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Local convergence of a superlinear iteration.** If `g x - x⋆ = o(x - x⋆)` as `x → x⋆`, then
there is a ball about `x⋆` that the iterates of `g` never leave, in which they converge to `x⋆`,
and the convergence is superlinear: `g^[k + 1] x₀ - x⋆ = o(g^[k] x₀ - x⋆)` as `k → ∞`. -/
theorem exists_forall_iterate_mem_ball_of_isLittleO {g : E → E} {xStar : E}
    (hg : (fun x ↦ g x - xStar) =o[𝓝 xStar] fun x ↦ x - xStar) :
    ∃ δ > 0, ∀ x₀ ∈ ball xStar δ, (∀ k, g^[k] x₀ ∈ ball xStar δ) ∧
      Tendsto (fun k ↦ g^[k] x₀) atTop (𝓝 xStar) ∧
      (fun k ↦ g^[k + 1] x₀ - xStar) =o[atTop] fun k ↦ g^[k] x₀ - xStar := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.def (half_pos one_pos))
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have hmem (k : ℕ) : g^[k] x₀ ∈ ball xStar δ := by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply', mem_ball_iff_norm]
      linarith [hball _ ih, mem_ball_iff_norm.1 ih, norm_nonneg (g^[k] x₀ - xStar)]
  have hbound (k : ℕ) : ‖g^[k] x₀ - xStar‖ ≤ (1 / 2) ^ k * ‖x₀ - xStar‖ := by
    simpa only [Function.iterate_zero_apply] using
      le_geom (u := fun n ↦ ‖g^[n] x₀ - xStar‖) (by norm_num : (0 : ℝ) ≤ 1 / 2) k
        (fun n _ ↦ by simpa only [Function.iterate_succ_apply'] using hball _ (hmem n))
  have htend : Tendsto (fun k ↦ g^[k] x₀) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using hpow.mul_const ‖x₀ - xStar‖
  refine ⟨hmem, htend, ?_⟩
  simpa only [Function.iterate_succ_apply', Function.comp_def] using hg.comp_tendsto htend

end Iterate

end TauCeti
