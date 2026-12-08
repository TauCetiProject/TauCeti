/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Topology.Circle.Degree

/-!
# Continuous phases of circle-valued maps

The real exponential `Circle.exp t = exp (i t)` is a covering map of the unit circle. A *phase* of
a circle-valued map `u` is a real function `φ` with `u = exp (i φ)`. On a real normed space `E` of
dimension at least two, a continuous map `u : E → S¹` tending to `1` at infinity has a continuous
phase which equals the principal argument `arg u` outside a ball
(`Circle.exists_continuous_exp_eq_and_eq_arg`). The space is simply connected, so `u` lifts
through the covering; outside a ball where `|u - 1| < 1`, the lift and `arg u` are two continuous
lifts of `u` on the connected exterior of the ball, so they differ by a constant multiple of `2π`
(`Circle.exists_int_forall_eq_add_of_exp_eq`), which is subtracted. On the line the statement
fails: a map winding once around the circle between `-∞` and `+∞` has no phase tending to `0` at
both ends.
-/

public section

open Filter Set Topology
open scoped Real

namespace Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A continuous phase equal to the argument near infinity.** On a real normed space of
dimension at least two, a continuous map `u : E → S¹` tending to `1` at infinity is
`exp (i φ)` for a continuous real function `φ` which is the principal argument of `u` outside some
ball. -/
theorem exists_continuous_exp_eq_and_eq_arg (hE : 1 < Module.rank ℝ E) {u : E → Circle}
    (hu : Continuous u) (hu₁ : Tendsto u (cocompact E) (𝓝 1)) :
    ∃ φ : E → ℝ, Continuous φ ∧ (∀ z, exp (φ z) = u z) ∧
      ∃ R, ∀ z, R < ‖z‖ → φ z = Complex.arg (u z) := by
  -- A continuous lift of `u` through the covering `t ↦ exp (i t)` of the simply connected space.
  obtain ⟨ψ, -, hψ⟩ := (isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨u, hu⟩ 0
    (Complex.arg (u 0)) (exp_arg _)).exists
  have hψu (z : E) : exp (ψ z) = u z := congrFun hψ z
  -- Outside a ball, `u` lies in the slit plane.
  obtain ⟨R, hR⟩ : ∃ R, ∀ z : E, R < ‖z‖ → (u z : ℂ) ∈ Complex.slitPlane := by
    have ht := (continuous_subtypeVal.tendsto (1 : Circle)).comp hu₁
    rw [coe_one] at ht
    obtain ⟨K, hK, hKu⟩ := hasBasis_cocompact.eventually_iff.1
      (ht.eventually (Metric.ball_mem_nhds (1 : ℂ) one_pos))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨R, fun z hz ↦ Complex.ball_one_subset_slitPlane (hKu fun hzK ↦
      (mem_closedBall_zero_iff.1 (hR hzK)).not_gt hz)⟩
  -- On the connected exterior `A` of the ball, `ψ` and `arg u` are continuous lifts of `u`, so
  -- they differ by a constant `m * (2 * π)`, which is subtracted.
  set A : Set E := (Metric.closedBall 0 R)ᶜ
  have hA (z : A) : R < ‖(z : E)‖ :=
    lt_of_not_ge fun h ↦ z.property (mem_closedBall_zero_iff.2 h)
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1
    (TauCeti.isPreconnected_compl_closedBall hE 0 R)
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_eq (G := fun z : A ↦ ψ z)
    (G' := fun z : A ↦ Complex.arg (u z)) (ψ.continuous.comp continuous_subtypeVal)
    (continuous_iff_continuousAt.2 fun z ↦ (Complex.continuousAt_arg (hR z (hA z))).comp
      (f := fun z : A ↦ (u z : ℂ))
      (continuous_subtypeVal.comp (hu.comp continuous_subtypeVal)).continuousAt)
    fun z ↦ (hψu z).trans (exp_arg (u z)).symm
  refine ⟨fun z ↦ ψ z - m * (2 * π), ψ.continuous.sub continuous_const, fun z ↦ ?_, R,
    fun z hz ↦ ?_⟩
  · rw [exp_sub, hψu, exp_int_mul_two_pi, div_one]
  · have := hm ⟨z, fun h ↦ (mem_closedBall_zero_iff.1 h).not_gt hz⟩
    dsimp only at this ⊢
    linarith

end Circle
