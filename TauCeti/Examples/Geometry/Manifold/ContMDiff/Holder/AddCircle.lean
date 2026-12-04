/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Normed.Group.AddCircle

/-!
# The Hölder class of `|x|` on the circle

On `AddCircle p`, for any period `p > 0`, the function `θ ↦ ‖θ‖`, equal near `0` to `x ↦ |x|`, is
`C^{0,1}` (`Examples.contMDiffHolder_norm_addCircle`) and not `C^1`
(`Examples.not_contMDiffAt_norm_addCircle_zero`), so it is not `C^{1,α}` for any `α`
(`Examples.not_contMDiffHolderAt_norm_addCircle_zero`).

The positive statement goes through `AddCircle.contMDiffHolder_of_holderWith_comp_coe`, since the
lift of the norm to `ℝ` is `1`-Lipschitz (`AddCircle.lipschitzWith_norm_coe`).
-/

public section

open scoped Manifold NNReal Topology

namespace TauCeti.Examples

variable {p : ℝ} [Fact (0 < p)]

/-- On `AddCircle p`, the norm `θ ↦ ‖θ‖`, equal near `0` to `x ↦ |x|`, is `C^{0,1}`. -/
theorem contMDiffHolder_norm_addCircle :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 0 1 fun θ : AddCircle p ↦ ‖θ‖ :=
  AddCircle.contMDiffHolder_of_holderWith_comp_coe continuous_norm
    (holderWith_one.2 AddCircle.lipschitzWith_norm_coe)

/-- On `AddCircle p`, the norm `θ ↦ ‖θ‖` is not `C^1` at `0`: near `0` it is `x ↦ |x|`. -/
theorem not_contMDiffAt_norm_addCircle_zero :
    ¬ ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ : AddCircle p ↦ ‖θ‖) 0 := by
  intro h
  have hp : 0 < p := Fact.out
  have hcomp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1
      ((fun θ : AddCircle p ↦ ‖θ‖) ∘ ((↑) : ℝ → AddCircle p)) 0 :=
    (by simpa using h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ : AddCircle p ↦ ‖θ‖)
      ((0 : ℝ) : AddCircle p)).comp 0 (AddCircle.contMDiff_coe p 1 0)
  have hd : DifferentiableAt ℝ ((fun θ : AddCircle p ↦ ‖θ‖) ∘ ((↑) : ℝ → AddCircle p)) 0 :=
    (contMDiffAt_iff_contDiffAt.1 hcomp).differentiableAt one_ne_zero
  have heq : ((fun θ : AddCircle p ↦ ‖θ‖) ∘ ((↑) : ℝ → AddCircle p)) =ᶠ[𝓝 0] abs := by
    have hball : Metric.ball (0 : ℝ) (p / 2) ∈ 𝓝 0 := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hball] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact (AddCircle.norm_coe_eq_abs_iff p hp.ne').2 (by rw [abs_of_pos hp]; exact ht.le)
  exact not_differentiableAt_abs_zero (hd.congr_of_eventuallyEq heq.symm)

/-- On `AddCircle p`, the norm `θ ↦ ‖θ‖` is not `C^{1,α}` at `0` for any `α`. -/
theorem not_contMDiffHolderAt_norm_addCircle_zero (α : ℝ≥0) :
    ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) 1 α (fun θ : AddCircle p ↦ ‖θ‖) 0 :=
  fun h ↦ not_contMDiffAt_norm_addCircle_zero h.contMDiffAt

end TauCeti.Examples
