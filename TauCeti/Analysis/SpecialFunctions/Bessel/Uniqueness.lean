/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint

/-!
# Initial-value uniqueness for Bessel's equation

Holomorphic solutions of `z² w'' + z w' + (z² - ν²) w = 0` on a preconnected open set
are determined by their value and first derivative at one nonzero point. In particular,
this holds on the principal slit plane, the domain of the standard Bessel functions.
No choice of a fundamental pair of solutions is needed for uniqueness.

The domain may contain the singular point `0`: only the point carrying the initial data
must be nonzero. Uniqueness near that ordinary point extends over the domain by the identity
principle. As a consequence, every nonzero zero of a nontrivial solution is simple, expressed
by the nonvanishing of its derivative.

The ordinary-point uniqueness theorem used here is
`TauCeti.eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq`.

## References

* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §9.1 (Bessel's equation).
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, §3.7
  (linear differential equations and initial-value uniqueness).
-/

public section

open Filter Set Topology

namespace Complex

/-- Two holomorphic solutions of Bessel's equation on a preconnected open set agree if
their values and first derivatives agree at one nonzero point. The domain itself may
contain `0`. -/
theorem eqOn_of_bessel_ode (ν : ℂ) {U : Set ℂ} {f g : ℂ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U) (hz₀0 : z₀ ≠ 0)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfode : ∀ z ∈ U,
      z ^ 2 * deriv (deriv f) z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0)
    (hgode : ∀ z ∈ U,
      z ^ 2 * deriv (deriv g) z + z * deriv g z + (z ^ 2 - ν ^ 2) * g z = 0)
    (hfg : f z₀ = g z₀) (hdfg : deriv f z₀ = deriv g z₀) : EqOn f g U := by
  have ha : AnalyticAt ℂ (fun z : ℂ => 1 / z) z₀ :=
    analyticAt_const.div analyticAt_id hz₀0
  have hb : AnalyticAt ℂ (fun z : ℂ => (z ^ 2 - ν ^ 2) / z ^ 2) z₀ :=
    ((analyticAt_id.pow 2).sub analyticAt_const).div
      (analyticAt_id.pow 2) (pow_ne_zero 2 hz₀0)
  refine TauCeti.eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq
    hU hUc hz₀ ha hb hf hg ?_ hfg hdfg
  filter_upwards [hU.mem_nhds hz₀, eventually_ne_nhds hz₀0] with z hz hz0
  have h₁ := hfode z hz
  have h₂ := hgode z hz
  field_simp
  linear_combination h₁ - h₂

/-- On the slit plane, a solution of Bessel's equation is uniquely determined by its
value and first derivative at any point. -/
theorem eqOn_slitPlane_of_bessel_ode (ν : ℂ) {f g : ℂ → ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ slitPlane)
    (hf : DifferentiableOn ℂ f slitPlane) (hg : DifferentiableOn ℂ g slitPlane)
    (hfode : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv f) z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0)
    (hgode : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv g) z + z * deriv g z + (z ^ 2 - ν ^ 2) * g z = 0)
    (hfg : f z₀ = g z₀) (hdfg : deriv f z₀ = deriv g z₀) : EqOn f g slitPlane :=
  eqOn_of_bessel_ode ν isOpen_slitPlane
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    hz₀ (slitPlane_ne_zero hz₀) hf hg hfode hgode hfg hdfg

/-- Every nonzero zero of a nontrivial holomorphic solution of Bessel's equation is simple.
Nontriviality means that the solution is nonzero somewhere in the domain. -/
theorem deriv_ne_zero_of_bessel_ode (ν : ℂ) {U : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U) (hz₀0 : z₀ ≠ 0)
    (hf : DifferentiableOn ℂ f U)
    (hfode : ∀ z ∈ U,
      z ^ 2 * deriv (deriv f) z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0)
    (hfne : ∃ z ∈ U, f z ≠ 0) (hf₀ : f z₀ = 0) : deriv f z₀ ≠ 0 := by
  intro hdf₀
  have heq : EqOn f (fun _ => 0) U :=
    eqOn_of_bessel_ode ν hU hUc hz₀ hz₀0 hf (differentiableOn_const 0) hfode
      (by simp) hf₀ (by simpa using hdf₀)
  obtain ⟨z, hz, hzne⟩ := hfne
  exact hzne (heq hz)

end Complex
