/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.FDeriv.InverseProduct

/-!
# Proportionality of holomorphic solutions of first-order linear equations

Two holomorphic functions `Y`, `W` on a preconnected open set `U ⊆ ℂ`, with values in a complete
normed algebra, that satisfy the same equation `Φ' = A Φ` on a dense subset of `U`, with `Y`
invertible at one point of `U`, differ by a constant right factor on `U`
(`IsOpen.exists_eq_mul_const_of_hasDerivAt_mul`). On a ball around that point where `Y` is
invertible, `Y⁻¹ W` is holomorphic with derivative vanishing on a dense subset, hence everywhere by
continuity, so it is constant there; the identity theorem extends `W = Y C` to `U`. The coefficient
`A` is arbitrary: the equation is only used where it holds, and `W` may vanish. For scalar
functions this says that two solutions `u`, `v` of `y' = p y`, with `v` nonzero at one point, are
proportional (`IsOpen.exists_eq_const_mul_of_hasDerivAt_mul`).

## Main results

* `IsOpen.exists_eq_mul_const_of_hasDerivAt_mul`: solutions of `Φ' = A Φ` differ by a constant
  right factor.
* `IsOpen.exists_eq_const_mul_of_hasDerivAt_mul`: proportionality of solutions of `y' = p y`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- **Solutions of a linear equation differ by a constant right factor.** Let `Y` and `W` be
holomorphic on a preconnected open set `U ⊆ ℂ`, with values in a complete normed algebra, and let
them satisfy the same equation `Φ' = A Φ` at the points of `U ∩ S` for a dense set `S`. If `Y` is
invertible at a point `z₀ ∈ U`, then `W = Y C` on `U` for a constant `C`. -/
theorem _root_.IsOpen.exists_eq_mul_const_of_hasDerivAt_mul {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {U S : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hS : Dense S) {A Y W : ℂ → B} (hY : DifferentiableOn ℂ Y U) (hW : DifferentiableOn ℂ W U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hunit : IsUnit (Y z₀))
    (hY' : ∀ z ∈ U ∩ S, HasDerivAt Y (A z * Y z) z)
    (hW' : ∀ z ∈ U ∩ S, HasDerivAt W (A z * W z) z) :
    ∃ C : B, ∀ z ∈ U, W z = Y z * C := by
  -- A ball around `z₀` inside `U` on which `Y` is invertible.
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hz₀)
    ((hY.continuousOn.continuousAt (hU.mem_nhds hz₀)) (Units.isOpen.mem_nhds hunit)))
  -- On the ball, `Y⁻¹ W` is holomorphic with derivative vanishing on `S`, hence everywhere.
  have hR : DifferentiableOn ℂ (fun ξ ↦ Ring.inverse (Y ξ) * W ξ) (Metric.ball z₀ ε) :=
    fun z hz ↦ have hz' := hU.mem_nhds (hball hz).1
      (((hY.differentiableAt hz').hasFDerivAt.ringInverse (hball hz).2).differentiableAt.mul
        (hW.differentiableAt hz')).differentiableWithinAt
  have hzero : EqOn (deriv fun ξ ↦ Ring.inverse (Y ξ) * W ξ) 0 (Metric.ball z₀ ε ∩ S) :=
    fun z hz ↦ by
      have hzU := (hball hz.1).1
      have h := (hW.differentiableAt (hU.mem_nhds hzU)).hasFDerivAt_ringInverse_mul_mul_zero
        (B₁ := fun _ ↦ 1) (Ω₁ := 0) (Ω₂ := fun v ↦ v • A z) (differentiableAt_const 1)
        (hY.differentiableAt (hU.mem_nhds hzU))
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz.1) fun t ht ↦ (hball ht).2)
        (fun v ↦ by simp)
        (fun v ↦ by simp [(hY' z ⟨hzU, hz.2⟩).hasFDerivAt.fderiv])
        (fun v ↦ by simp [(hW' z ⟨hzU, hz.2⟩).hasFDerivAt.fderiv])
      simpa using h.hasDerivAt.deriv
  have hzero' := hzero.of_subset_closure (hR.deriv Metric.isOpen_ball).continuousOn
    continuousOn_const inter_subset_left (hS.open_subset_closure_inter Metric.isOpen_ball)
  obtain ⟨C, hC⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z₀ ε).isPreconnected hR fun z hz ↦ hzero' hz
  -- The identity theorem extends `W = Y C` from the ball to `U`.
  refine ⟨C, fun z hz ↦ (hW.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    ((hY.mul_const C).analyticOnNhd hU) hUc hz₀ ?_ hz⟩
  filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz
  rw [← hC z hz, Ring.mul_inverse_cancel_left _ _ (hball hz).2]

/-- Two holomorphic functions `u`, `v` on a preconnected open set `U ⊆ ℂ` that satisfy the same
first-order linear equation `y' = p y` at the points of `U ∩ S` for a dense set `S`, with `v`
nonzero at a point `z₀ ∈ U`, are proportional on `U`: `u = C v` for a constant `C`. -/
theorem _root_.IsOpen.exists_eq_const_mul_of_hasDerivAt_mul {U S : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hS : Dense S) {p u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hv : DifferentiableOn ℂ v U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hv₀ : v z₀ ≠ 0)
    (hu' : ∀ z ∈ U ∩ S, HasDerivAt u (p z * u z) z)
    (hv' : ∀ z ∈ U ∩ S, HasDerivAt v (p z * v z) z) :
    ∃ C : ℂ, ∀ z ∈ U, u z = C * v z := by
  obtain ⟨C, hC⟩ := hU.exists_eq_mul_const_of_hasDerivAt_mul hUc hS hv hu hz₀
    (isUnit_iff_ne_zero.2 hv₀) hv' hu'
  exact ⟨C, fun z hz ↦ (hC z hz).trans (mul_comm _ _)⟩

end TauCeti
