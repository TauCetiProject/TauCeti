/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
import TauCeti.Dynamics.Flow.Orbit.Integral
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Equilibrium states of cohomologous potentials of a flow

A continuous function `G` is a coboundary for a real flow `ϕ` if a continuous `u` has
`u (ϕ t x) - u x = ∫ s in 0..t, G (ϕ s x)` for all `t` and `x`. Adding a coboundary to a potential
does not change its equilibrium states (`Flow.isFlowEquilibriumState_add_coboundary_iff`), and
neither does adding a constant (`Flow.isFlowEquilibriumState_add_const_iff`). The entropy may be
infinite.
-/

public section

open Dynamics MeasureTheory Set TauCeti

namespace Flow

variable {X : Type*} [UniformSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ϕ : Flow ℝ X} {ν : ProbabilityMeasure X}

/-- **Cohomologous potentials have the same equilibrium states.** Adding to a potential a flow
coboundary `G`, for which `u (ϕ t x) - u x = ∫ s in 0..t, G (ϕ s x)`, does not change its
equilibrium states. -/
theorem isFlowEquilibriumState_add_coboundary_iff (F : C(X, ℝ)) {u G : C(X, ℝ)}
    (h : ∀ (t : ℝ) (x : X), u (ϕ t x) - u x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    IsFlowEquilibriumState ϕ (F + G) ν ↔ IsFlowEquilibriumState ϕ F ν := by
  rw [isFlowEquilibriumState_iff_timeOne, isFlowEquilibriumState_iff_timeOne,
    flowTimeOnePotential_add, flowTimeOnePotential_eq_of_coboundary ϕ h]
  exact and_congr_right fun _ ↦ isEquilibriumState_add_coboundary_iff
    ((continuous_flowTimeOnePotential ϕ F).integrable_of_compactSpace) u

/-- Adding a constant to a potential does not change its equilibrium states. -/
theorem isFlowEquilibriumState_add_const_iff (F : C(X, ℝ)) (c : ℝ) :
    IsFlowEquilibriumState ϕ (F + ContinuousMap.const X c) ν ↔ IsFlowEquilibriumState ϕ F ν := by
  rw [isFlowEquilibriumState_iff_timeOne, isFlowEquilibriumState_iff_timeOne,
    flowTimeOnePotential_add, flowTimeOnePotential_const, Pi.add_def]
  exact and_congr_right fun _ ↦ isEquilibriumState_add_const_iff
    ((continuous_flowTimeOnePotential ϕ F).integrable_of_compactSpace) c

/-- Adding a flow coboundary and a constant to a potential does not change its equilibrium
states. -/
theorem isFlowEquilibriumState_add_coboundary_add_const_iff (F : C(X, ℝ)) {u G : C(X, ℝ)}
    (h : ∀ (t : ℝ) (x : X), u (ϕ t x) - u x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) (c : ℝ) :
    IsFlowEquilibriumState ϕ (F + G + ContinuousMap.const X c) ν ↔
      IsFlowEquilibriumState ϕ F ν :=
  (isFlowEquilibriumState_add_const_iff _ c).trans (isFlowEquilibriumState_add_coboundary_iff F h)

/-- Adding to a potential a continuous function `G` that is the derivative of a continuous `u`
along the flow does not change its equilibrium states. -/
theorem isFlowEquilibriumState_add_of_hasDerivAt_iff (F : C(X, ℝ)) {u G : C(X, ℝ)}
    (h : ∀ x, HasDerivAt (fun t ↦ u (ϕ t x)) (G x) 0) :
    IsFlowEquilibriumState ϕ (F + G) ν ↔ IsFlowEquilibriumState ϕ F ν :=
  isFlowEquilibriumState_add_coboundary_iff F
    (ϕ.sub_eq_intervalIntegral_of_hasDerivAt G.continuous h)

/-- Adding a continuous derivative `G` of a continuous `u` along the flow and a constant `c` to a
potential does not change its equilibrium states. -/
theorem isFlowEquilibriumState_add_of_hasDerivAt_add_const_iff (F : C(X, ℝ)) {u G : C(X, ℝ)}
    (h : ∀ x, HasDerivAt (fun t ↦ u (ϕ t x)) (G x) 0) (c : ℝ) :
    IsFlowEquilibriumState ϕ (F + G + ContinuousMap.const X c) ν ↔
      IsFlowEquilibriumState ϕ F ν :=
  isFlowEquilibriumState_add_coboundary_add_const_iff F
    (ϕ.sub_eq_intervalIntegral_of_hasDerivAt G.continuous h) c

end Flow
