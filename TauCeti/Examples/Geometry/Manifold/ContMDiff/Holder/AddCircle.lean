/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Hölder class of `|x|` on the circle

Part of the second Check of HolderMapsBetweenManifolds §2.5: on `AddCircle 1`, the function
`θ ↦ ‖θ‖`, equal near `0` to `x ↦ |x|`, is `C^{0,1}` (`Examples.contMDiffHolder_norm_addCircle`)
and not `C^1` (`Examples.not_contMDiffAt_norm_addCircle_zero`), so it is not `C^{1,α}` for any
`α` (`Examples.not_contMDiffHolderAt_norm_addCircle_zero`).

The positive statement goes through `Examples.contMDiffHolder_of_holderWith_comp_coe`: since the
inverse of every extended chart of `AddCircle p` is the quotient map `ℝ → AddCircle p` on its
target (`AddCircle.extChartAt_symm_apply`), a continuous function `g` on the circle whose lift
`g ∘ (↑)` is `α`-Hölder on `ℝ` is `C^{0,α}`.
-/

public section

open Set
open scoped Manifold NNReal Topology

namespace TauCeti.Examples

variable {p : ℝ} [Fact (0 < p)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous function on `AddCircle p` whose lift to `ℝ` is `α`-Hölder is `C^{0,α}`. -/
theorem contMDiffHolder_of_holderWith_comp_coe {g : AddCircle p → F} {C α : ℝ≥0}
    (hgc : Continuous g) (hg : HolderWith C α (g ∘ ((↑) : ℝ → AddCircle p))) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) 0 α g := by
  refine contMDiffHolder_iff.2 fun x ↦ contMDiffHolderAt_iff.2 ?_
  set T := (extChartAt 𝓘(ℝ) x).target
  have hT : IsOpen T := isOpen_extChartAt_target x
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT _ (mem_extChartAt_target x)
  have hrep (y : ℝ) (hy : y ∈ range 𝓘(ℝ) ∩ Metric.ball (extChartAt 𝓘(ℝ) x x) r) :
      writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, F) x g y = g y := by
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
      Function.comp_apply, AddCircle.extChartAt_symm_apply x (hrT hy.2)]
    rfl
  refine ⟨hgc.continuousAt, r, hr, C, fun y hy ↦ ⟨hrT hy.2, by simp⟩, ?_, ?_⟩
  · rw [Nat.cast_zero, contDiffOn_zero]
    exact ((hgc.comp (AddCircle.continuous_mk' p)).continuousOn).congr fun y hy ↦ hrep y hy
  · rw [holderOnWith_iteratedFDerivWithin_zero_iff, holderOnWith_iff_dist_le]
    intro y hy w hw
    rw [hrep y hy, hrep w hw]
    exact hg.dist_le y w

omit [Fact (0 < p)] in
/-- The norm of `AddCircle p` lifts to a `1`-Lipschitz function on `ℝ`. -/
theorem holderWith_norm_comp_coe :
    HolderWith 1 1 ((fun θ : AddCircle p ↦ ‖θ‖) ∘ ((↑) : ℝ → AddCircle p)) := by
  rw [holderWith_one]
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  simp only [Function.comp_apply, NNReal.coe_one, one_mul, Real.dist_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

/-- On `AddCircle p`, the norm `θ ↦ ‖θ‖`, equal near `0` to `x ↦ |x|`, is `C^{0,1}`. -/
theorem contMDiffHolder_norm_addCircle :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 0 1 fun θ : AddCircle p ↦ ‖θ‖ :=
  contMDiffHolder_of_holderWith_comp_coe continuous_norm holderWith_norm_comp_coe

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
