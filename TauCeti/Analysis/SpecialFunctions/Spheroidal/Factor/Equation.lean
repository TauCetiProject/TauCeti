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
import TauCeti.Analysis.SpecialFunctions.Spheroidal.RegularSolution

/-!
# Uniqueness and continuation for the spheroidal factor equation

For the factor equation of DLMF §30.2 after removing the endpoint weight, initial data at any
point determine a holomorphic solution on a connected open set, even at the singular points
`±1`. The equation propagates from any point of a preconnected set of analyticity. On open
convex sets, solutions extend across ordinary boundary points.

At the singular points `±1` the value alone determines an analytic solution, because a solution
analytic at `1` is `g(1)` times the solution `TauCeti.factorRegular` normalized at `1`. Hence a
solution analytic on a preconnected set containing `1` (or `-1`) that vanishes there vanishes
identically, and two solutions regular at `1` are proportional.

## Main results

* `IsOpen.eqOn_of_spheroidal_factor_equation`: two holomorphic solutions on a connected open set
  with the same initial data at a point agree.
* `AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_one_eq_zero`,
  `AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_neg_one_eq_zero`: a solution
  analytic on a preconnected set containing `1` (resp. `-1`) and vanishing there is zero.
* `AnalyticOnNhd.exists_eqOn_const_mul_of_spheroidal_factor_equation`: of two solutions analytic
  on a preconnected set containing `1`, the second is a multiple of the first unless the first
  vanishes identically.
* `AnalyticOnNhd.spheroidal_factor_equation_of_eventually`: the equation propagates from a point
  through a preconnected set of analyticity.
* `DifferentiableOn.exists_analyticAt_of_spheroidal_factor_equation`: solutions on an open convex
  set extend across its ordinary boundary points.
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

variable {z₀ : ℂ}

/-- Two functions holomorphic on a connected open set `U` that solve the factor equation near
`z₀ ∈ U` and have the same value and derivative there agree on `U`. -/
theorem _root_.IsOpen.eqOn_of_spheroidal_factor_equation {g₁ g₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U) (hg₁ : DifferentiableOn ℂ g₁ U)
    (hg₂ : DifferentiableOn ℂ g₂ U)
    (h₁ : ∀ᶠ z in 𝓝 z₀, (1 - z ^ 2) * deriv (deriv g₁) z - 2 * (m + 1) * z * deriv g₁ z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g₁ z = 0)
    (h₂ : ∀ᶠ z in 𝓝 z₀, (1 - z ^ 2) * deriv (deriv g₂) z - 2 * (m + 1) * z * deriv g₂ z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g₂ z = 0)
    (h : g₁ z₀ = g₂ z₀) (h' : deriv g₁ z₀ = deriv g₂ z₀) : EqOn g₁ g₂ U := by
  by_cases hn : 1 - z₀ ^ 2 = 0
  · have ha := hg₁.analyticOnNhd hU
    have hb := hg₂.analyticOnNhd hU
    apply ha.eqOn_of_preconnected_of_eventuallyEq hb hUc hz₀
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp hn).symm with rfl | rfl
    · refine ((ha _ hz₀).eventuallyEq_mul_factorRegular
        (h₁.filter_mono nhdsWithin_le_nhds)).trans ?_
      rw [h]
      exact ((hb _ hz₀).eventuallyEq_mul_factorRegular (h₂.filter_mono nhdsWithin_le_nhds)).symm
    · refine ((ha _ hz₀).eventuallyEq_mul_factorRegular_neg
        (h₁.filter_mono nhdsWithin_le_nhds)).trans ?_
      rw [h]
      exact ((hb _ hz₀).eventuallyEq_mul_factorRegular_neg
        (h₂.filter_mono nhdsWithin_le_nhds)).symm
  refine eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq hU hUc hz₀
    (analyticAt_firstCoeff (m := m) hn)
    (analyticAt_zerothCoeff (m := m) (lam := lam) (c2 := c2) hn) hg₁ hg₂ ?_ h h'
  filter_upwards [h₁, h₂, eventually_one_sub_sq_ne_zero hn] with z hz₁ hz₂ hz
  rw [monic_factor_equation hz hz₁, monic_factor_equation hz hz₂]

/-! ### Solutions regular at an endpoint -/

/-- **Values at the endpoint `1`.** A solution of the factor equation that is analytic on a
preconnected set `U` containing `1` and vanishes at `1` vanishes on `U`. -/
theorem _root_.AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_one_eq_zero
    {g : ℂ → ℂ} {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U) (h1 : 1 ∈ U)
    (hode : ∀ᶠ z in 𝓝[≠] 1, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (hg1 : g 1 = 0) : EqOn g 0 U :=
  hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h1
    (((hg 1 h1).eventuallyEq_mul_factorRegular hode).trans (.of_forall fun z ↦ by simp [hg1]))

/-- **Values at the endpoint `-1`.** A solution of the factor equation that is analytic on a
preconnected set `U` containing `-1` and vanishes at `-1` vanishes on `U`. -/
theorem _root_.AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_neg_one_eq_zero
    {g : ℂ → ℂ} {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U) (h1 : -1 ∈ U)
    (hode : ∀ᶠ z in 𝓝[≠] (-1), (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (hg1 : g (-1) = 0) : EqOn g 0 U :=
  hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h1
    (((hg _ h1).eventuallyEq_mul_factorRegular_neg hode).trans (.of_forall fun z ↦ by simp [hg1]))

/-- **The solutions regular at `1` form a line.** If `g₁` and `g₂` are analytic on a preconnected
set `U` containing `1`, solve the factor equation near `1`, and `g₁` does not vanish identically
on `U`, then `g₂` is a constant multiple of `g₁` on `U`. -/
theorem _root_.AnalyticOnNhd.exists_eqOn_const_mul_of_spheroidal_factor_equation
    {g₁ g₂ : ℂ → ℂ} {U : Set ℂ} (hg₁ : AnalyticOnNhd ℂ g₁ U) (hg₂ : AnalyticOnNhd ℂ g₂ U)
    (hU : IsPreconnected U) (h1 : 1 ∈ U)
    (hode₁ : ∀ᶠ z in 𝓝[≠] 1, (1 - z ^ 2) * deriv (deriv g₁) z - 2 * (m + 1) * z * deriv g₁ z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g₁ z = 0)
    (hode₂ : ∀ᶠ z in 𝓝[≠] 1, (1 - z ^ 2) * deriv (deriv g₂) z - 2 * (m + 1) * z * deriv g₂ z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g₂ z = 0)
    (hne : ∃ z ∈ U, g₁ z ≠ 0) : ∃ a, EqOn g₂ (fun z ↦ a * g₁ z) U := by
  have h0 : g₁ 1 ≠ 0 := by
    obtain ⟨z, hz, hgz⟩ := hne
    exact fun h ↦ hgz
      (hg₁.eqOn_zero_of_spheroidal_factor_equation_of_apply_one_eq_zero hU h1 hode₁ h hz)
  refine ⟨g₂ 1 / g₁ 1,
    hg₂.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul hg₁) hU h1 ?_⟩
  filter_upwards [(hg₁ 1 h1).eventuallyEq_mul_factorRegular hode₁,
    (hg₂ 1 h1).eventuallyEq_mul_factorRegular hode₂] with z hz₁ hz₂
  rw [hz₂, hz₁]
  field_simp

/-! ### Propagation and continuation -/

/-- A function analytic on a preconnected set containing `z₀` that solves the factor equation
near `z₀` solves it throughout the set. -/
theorem _root_.AnalyticOnNhd.spheroidal_factor_equation_of_eventually {g : ℂ → ℂ} {U : Set ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (h : ∀ᶠ z in 𝓝 z₀, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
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
  exact hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀ h hz

/-- A solution of the spheroidal factor equation on an open convex set extends
analytically across each ordinary boundary point. It suffices to check the equation near
any one point of the set. -/
theorem _root_.DifferentiableOn.exists_analyticAt_of_spheroidal_factor_equation
    {g : ℂ → ℂ} {U : Set ℂ} {ζ : ℂ}
    (hg : DifferentiableOn ℂ g U) (hU : IsOpen U) (hUc : Convex ℝ U) (hz₀ : z₀ ∈ U)
    (h : ∀ᶠ z in 𝓝 z₀, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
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
    ((hg.analyticOnNhd hU).spheroidal_factor_equation_of_eventually hUc.isPreconnected hz₀ h hz)

end TauCeti
