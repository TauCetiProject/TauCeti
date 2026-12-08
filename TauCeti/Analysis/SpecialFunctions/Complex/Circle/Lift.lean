/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Continuous phases of circle-valued maps

The real exponential `Circle.exp t = exp (i t)` is a covering map of the unit circle, and locally
it has a smooth inverse given by the argument. A *phase* of a circle-valued map `u` is a real
function `φ` with `u = exp (i φ)`. This file records two properties of continuous phases.

* **Phases vanishing at infinity.** On a real normed space `E` of dimension at least two, a
  continuous map `u : E → S¹` tending to `1` at infinity has a continuous phase which equals the
  principal argument `arg u` outside a ball (`Circle.exists_continuous_exp_eq_and_eq_arg`). The
  space is simply connected, so `u` lifts through the covering; outside a ball where
  `|u - 1| < 1`, the lift differs from `arg u` by a continuous function with values in `2πℤ` on
  the connected exterior of the ball, hence by a constant multiple of `2π`, which is subtracted.
  On the line the statement fails: a map winding once around the circle between `-∞` and `+∞`
  has no phase tending to `0` at both ends.
* **Smoothness.** A continuous phase `φ` of a smooth circle-valued map `u` is as smooth as `u`
  (`Circle.contDiff_of_forall_exp_eq`): near a point `z₀`, the phase stays within `π` of `φ z₀`,
  where it is `φ z₀ + arg (u / u z₀)`, and the argument is smooth on the slit plane
  (`Complex.contDiffAt_arg`). Continuity is essential: the phase is only determined up to a
  locally constant multiple of `2π`, and a discontinuous choice of phases need not be smooth.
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
  set A : Set E := (Metric.closedBall 0 R)ᶜ
  have hA (z : E) : z ∈ A ↔ R < ‖z‖ := by simp [A]
  -- On the exterior `A` of the ball, `ψ - arg u` takes values in `2πℤ`, so it is constant.
  set d : E → ℝ := fun z ↦ ψ z - Complex.arg (u z)
  have hdc : ContinuousOn d A := fun z hz ↦
    (ψ.continuous.continuousAt.sub ((Complex.continuousAt_arg (hR z ((hA z).1 hz))).comp
      (f := fun z ↦ (u z : ℂ)) (continuous_subtypeVal.comp hu).continuousAt)).continuousWithinAt
  have hdZ : MapsTo d A (AddSubgroup.zmultiples (2 * π) : Set ℝ) := fun z _ ↦ by
    obtain ⟨m, hm⟩ := exp_eq_exp.1 ((hψu z).trans (exp_arg (u z)).symm)
    exact ⟨m, by simp [d, hm, zsmul_eq_mul]⟩
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨z₁, hz₁⟩ := NormedSpace.exists_lt_norm ℝ E R
  have hdconst (z : E) (hz : z ∈ A) : d z = d z₁ :=
    (TauCeti.isPreconnected_compl_closedBall hE 0 R).constant_of_mapsTo
      (isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples (2 * π)))
      hdc hdZ hz ((hA z₁).2 hz₁)
  -- Subtracting the constant `d z₁ ∈ 2πℤ` gives the phase.
  obtain ⟨m, hm⟩ := hdZ ((hA z₁).2 hz₁)
  refine ⟨fun z ↦ ψ z - d z₁, ψ.continuous.sub continuous_const, fun z ↦ ?_, R, fun z hz ↦ ?_⟩
  · dsimp only
    rw [show ψ z - d z₁ = ψ z - m * (2 * π) by simp [← hm, zsmul_eq_mul], exp_sub, hψu,
      exp_int_mul_two_pi, div_one]
  · simp only [← hdconst z ((hA z).2 hz), d, sub_sub_cancel]

/-- **A continuous phase of a smooth circle-valued map is smooth.** If `u : E → S¹` is `C^n` as a
complex-valued map and `φ : E → ℝ` is continuous with `u = exp (i φ)`, then `φ` is `C^n`: near each
point `z₀` it is `φ z₀ + arg (u / u z₀)`. -/
theorem contDiff_of_forall_exp_eq {n : WithTop ℕ∞} {u : E → Circle}
    (hu : ContDiff ℝ n fun z ↦ (u z : ℂ)) {φ : E → ℝ} (hφ : Continuous φ)
    (hexp : ∀ z, exp (φ z) = u z) : ContDiff ℝ n φ := by
  refine contDiff_iff_contDiffAt.2 fun z₀ ↦ ?_
  -- The quotient `g = u / u z₀`, which is `1` at `z₀`.
  set g : E → ℂ := fun z ↦ (u z : ℂ) * (u z₀ : ℂ)⁻¹
  have hg : ContDiff ℝ n g := hu.mul contDiff_const
  have hg₀ : g z₀ ∈ Complex.slitPlane := by
    simp [g]
  -- Near `z₀` the phase stays within `π` of `φ z₀`, where it is `φ z₀ + arg g`.
  have hnear : ∀ᶠ z in 𝓝 z₀, φ z = φ z₀ + Complex.arg (g z) := by
    have hI : Ioo (φ z₀ - π) (φ z₀ + π) ∈ 𝓝 (φ z₀) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [hφ.continuousAt.eventually_mem hI] with z hz
    have hgz : g z = exp (φ z - φ z₀) := by
      rw [exp_sub, coe_div, hexp, hexp, div_eq_mul_inv]
    rw [hgz, arg_exp (by linarith [hz.1]) (by linarith [hz.2])]
    ring
  exact (contDiffAt_const.add ((Complex.contDiffAt_arg hg₀).comp z₀ hg.contDiffAt))
    |>.congr_of_eventuallyEq hnear

end Circle
