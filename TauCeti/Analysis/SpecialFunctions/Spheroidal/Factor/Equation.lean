/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint

/-!
# Uniqueness and continuation for the spheroidal factor equation

For the factor equation of DLMF §30.2 after removing the endpoint weight, zero is an ordinary
point. Initial data there determine a holomorphic solution on a connected open set. The equation
propagates from zero on preconnected sets of analyticity. On open convex sets containing zero,
solutions extend across ordinary boundary points.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {m : ℕ} {lam c2 : ℂ}

/-- The factor equation divided by its leading coefficient. -/
private theorem monic_factor_equation {g : ℂ → ℂ} {z : ℂ} (hz : 1 - z ^ 2 ≠ 0)
    (h : (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    deriv (deriv g) z + -(2 * (m + 1) * z) / (1 - z ^ 2) * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) / (1 - z ^ 2) * g z = 0 := by
  field_simp
  linear_combination h

/-- The leading coefficient of the factor equation does not vanish near an ordinary point. -/
private theorem eventually_one_sub_sq_ne_zero {ζ : ℂ} (hζ : 1 - ζ ^ 2 ≠ 0) :
    ∀ᶠ z in 𝓝 ζ, 1 - z ^ 2 ≠ 0 :=
  (by fun_prop : ContinuousAt (fun z : ℂ ↦ 1 - z ^ 2) ζ).eventually_ne hζ

/-- The coefficient of `g'` in the monic factor equation is analytic at the ordinary points. -/
private theorem analyticAt_firstCoeff {z : ℂ} (hz : 1 - z ^ 2 ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ -(2 * (m + 1) * z) / (1 - z ^ 2)) z := by
  fun_prop (disch := exact hz)

/-- The coefficient of `g` in the monic factor equation is analytic at the ordinary points. -/
private theorem analyticAt_zerothCoeff {z : ℂ} (hz : 1 - z ^ 2 ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ (lam - m * (m + 1) + c2 * (1 - z ^ 2)) / (1 - z ^ 2)) z := by
  fun_prop (disch := exact hz)

/-- **Uniqueness at `0`.** Two functions holomorphic on a connected open set `U ∋ 0` that solve the
factor equation near `0` and have the same value and derivative at `0` agree on `U`. -/
theorem _root_.IsOpen.eqOn_of_spheroidal_factor_equation {g₁ g₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (h0 : 0 ∈ U) (hg₁ : DifferentiableOn ℂ g₁ U)
    (hg₂ : DifferentiableOn ℂ g₂ U)
    (h₁ : ∀ᶠ z in 𝓝 0, (1 - z ^ 2) * deriv (deriv g₁) z - 2 * (m + 1) * z * deriv g₁ z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g₁ z = 0)
    (h₂ : ∀ᶠ z in 𝓝 0, (1 - z ^ 2) * deriv (deriv g₂) z - 2 * (m + 1) * z * deriv g₂ z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g₂ z = 0)
    (h : g₁ 0 = g₂ 0) (h' : deriv g₁ 0 = deriv g₂ 0) : EqOn g₁ g₂ U := by
  refine eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq hU hUc h0
    (analyticAt_firstCoeff (m := m) (by simp))
    (analyticAt_zerothCoeff (m := m) (lam := lam) (c2 := c2) (by simp)) hg₁ hg₂ ?_ h h'
  filter_upwards [h₁, h₂, eventually_one_sub_sq_ne_zero (ζ := 0) (by simp)] with z hz₁ hz₂ hz
  rw [monic_factor_equation hz hz₁, monic_factor_equation hz hz₂]

/-- A function analytic on a preconnected set containing `0` that solves the factor equation
near `0` solves it throughout the set. -/
theorem _root_.AnalyticOnNhd.spheroidal_factor_equation_of_eventually {g : ℂ → ℂ} {U : Set ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (h : ∀ᶠ z in 𝓝 0, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) {z : ℂ} (hz : z ∈ U) :
    (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0 := by
  have hana : AnalyticOnNhd ℂ (fun z ↦ (1 - z ^ 2) * deriv (deriv g) z -
      2 * (m + 1) * z * deriv g z + (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z) U := by
    intro z hz
    have h := hg z hz
    have h' := h.deriv
    have := h'.deriv
    fun_prop
  exact hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 h hz

/-- A solution of the spheroidal factor equation on an open convex set containing zero extends
analytically across each ordinary boundary point. It suffices to check the equation near zero. -/
theorem _root_.DifferentiableOn.exists_analyticAt_of_spheroidal_factor_equation
    {g : ℂ → ℂ} {U : Set ℂ} {ζ : ℂ}
    (hg : DifferentiableOn ℂ g U) (hU : IsOpen U) (hUc : Convex ℝ U) (h0 : 0 ∈ U)
    (h : ∀ᶠ z in 𝓝 0, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (hζ : 1 - ζ ^ 2 ≠ 0) :
    ∃ v, AnalyticAt ℂ v ζ ∧ v =ᶠ[𝓝[U] ζ] g := by
  refine
    hU.exists_analyticAt_eventuallyEq_nhdsWithin_of_deriv_deriv_add_mul_deriv_add_mul_eq
    (h := 0) hUc (analyticAt_firstCoeff (m := m) hζ)
    (analyticAt_zerothCoeff (m := m) (lam := lam) (c2 := c2) hζ) analyticAt_const
    hg ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_one_sub_sq_ne_zero hζ)] with z hz hz1
  exact monic_factor_equation hz1
    ((hg.analyticOnNhd hU).spheroidal_factor_equation_of_eventually hUc.isPreconnected h0 h hz)

end TauCeti
