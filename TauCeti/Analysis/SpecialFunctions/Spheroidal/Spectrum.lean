/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import TauCeti.Analysis.SpecialFunctions.Spheroidal.EigenvalueFunction
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.Deriv.Parity

/-!
# Entire solutions of the spheroidal factor equation and the spheroidal spectrum

The substitution `w = (1 - z²) ^ (m / 2) g` in the spheroidal wave equation of order `m : ℕ`, with
eigenvalue parameter `λ` and `γ² = c2`, gives the factor equation

`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`.

The spheroidal eigenvalues are the real `λ` for which this equation has a nonzero entire solution
(DLMF §30.3(i)). This file defines that set, `TauCeti.spheroidalSpectrum m γ²`, and proves the
structural facts about entire solutions that do not need the spectral theory of a self-adjoint
operator.

* *Solutions regular at an endpoint.* A solution analytic on a preconnected set containing `1` (or
  `-1`) that vanishes there vanishes identically, because a solution analytic at `1` is `g(1)`
  times the solution `TauCeti.factorRegular` normalized at `1`. Hence two such solutions are
  proportional: the solutions regular at `1` form a line.
* *Simplicity and parity.* Every entire solution is regular at `1`, so the entire solutions at a
  given `(λ, γ²)` form a space of dimension at most one. Since `z ↦ g(-z)` is again a solution,
  every entire solution is even or odd, and so it is a multiple of the power series solution
  `TauCeti.factorSeries m λ γ² j` of the matching parity, which is then entire.
* *The spectrum.* Consequently `λ` lies in the spectrum if and only if one of the two power series
  solutions is entire, if and only if one of the eigenvalue functions `F_0(λ, γ²)`, `F_1(λ, γ²)`
  vanishes. The two series are never entire at the same time, and at a point of the spectrum every
  entire solution is a multiple of the entire one.

## Main definitions

* `TauCeti.spheroidalSpectrum`: the set of real `λ` for which the factor equation with real `γ²`
  has a nonzero entire solution.

## Main results

* `AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_one`,
  `AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_neg_one`: a solution analytic
  on a preconnected set containing `1` (resp. `-1`) and vanishing there is zero.
* `AnalyticOnNhd.exists_eqOn_const_mul_of_spheroidal_factor_equation`: of two solutions analytic
  on a preconnected set containing `1`, the second is a multiple of the first unless the first
  vanishes identically.
* `Differentiable.even_or_odd_of_spheroidal_factor_equation`: an entire solution is even or odd.
* `Differentiable.eq_factorSeries_of_spheroidal_factor_equation`: an entire solution `g` is
  `g(0) g_0 + g'(0) g_1`, in terms of the power series solutions `g_0`, `g_1`.
* `TauCeti.mem_spheroidalSpectrum_iff_differentiable_factorSeries`,
  `TauCeti.mem_spheroidalSpectrum_iff_factorEigenvalueFunction_eq_zero`: the spectrum in terms of
  the power series solutions and of the eigenvalue functions.
* `TauCeti.exists_eq_const_mul_factorSeries_of_spheroidal_factor_equation`: if the power series
  solution of parity `j` is entire, every entire solution is a multiple of it.

## References

* NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/>, §30.2 and §30.3(i).
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §8.6.
-/

public section

open Filter Metric Set

open scoped Topology

namespace TauCeti

variable {m : ℕ} {lam c2 : ℂ}

/-! ### Solutions regular at an endpoint -/

/-- **Values at the endpoint `1`.** A solution of the factor equation that is analytic on a
preconnected set `U` containing `1` and vanishes at `1` vanishes on `U`. -/
theorem _root_.AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_one {g : ℂ → ℂ}
    {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U) (h1 : 1 ∈ U)
    (hode : ∀ᶠ z in 𝓝[≠] 1, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (hg1 : g 1 = 0) : EqOn g 0 U :=
  hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h1
    (((hg 1 h1).eventuallyEq_mul_factorRegular hode).trans (.of_forall fun z ↦ by simp [hg1]))

/-- **Values at the endpoint `-1`.** A solution of the factor equation that is analytic on a
preconnected set `U` containing `-1` and vanishes at `-1` vanishes on `U`. -/
theorem _root_.AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_neg_one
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
    exact fun h ↦ hgz (hg₁.eqOn_zero_of_spheroidal_factor_equation_of_apply_one hU h1 hode₁ h hz)
  refine ⟨g₂ 1 / g₁ 1,
    hg₂.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul hg₁) hU h1 ?_⟩
  filter_upwards [(hg₁ 1 h1).eventuallyEq_mul_factorRegular hode₁,
    (hg₂ 1 h1).eventuallyEq_mul_factorRegular hode₂] with z hz₁ hz₂
  rw [hz₂, hz₁]
  field_simp

/-! ### Parity -/

/-- **Parity of entire solutions.** An entire solution of the factor equation is even or odd. -/
theorem _root_.Differentiable.even_or_odd_of_spheroidal_factor_equation {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    g.Even ∨ g.Odd := by
  by_cases hne : ∃ z, g z ≠ 0
  swap
  · simp only [not_exists, not_not] at hne
    exact .inl fun z ↦ by simp [hne]
  -- `z ↦ g (-z)` is an entire solution as well, so it is `a g` for a constant `a`
  obtain ⟨a, ha⟩ := AnalyticOnNhd.exists_eqOn_const_mul_of_spheroidal_factor_equation
    (g₂ := fun z ↦ g (-z)) (fun z _ ↦ hg.analyticAt z)
    (fun z _ ↦ (hg.comp differentiable_neg).analyticAt z) isPreconnected_univ (mem_univ 1)
    (.of_forall hode) (.of_forall fun z ↦ spheroidal_factor_equation_comp_neg (hode (-z)))
    (by simpa using hne)
  -- applying the reflection twice gives `a² = 1`
  have ha2 : a ^ 2 = 1 := by
    obtain ⟨z, hz⟩ := hne
    have h1 : g (-z) = a * g z := ha (mem_univ z)
    have h2 : g z = a * g (-z) := by simpa using ha (mem_univ (-z))
    exact mul_right_cancel₀ hz (by linear_combination -a * h1 - h2)
  rcases sq_eq_one_iff.mp ha2 with rfl | rfl
  · exact .inl fun z ↦ by simpa using ha (mem_univ z)
  · exact .inr fun z ↦ by simpa using ha (mem_univ z)

/-! ### Entire solutions and the power series solutions -/

variable {j : ℕ}

/-- A solution on the unit disc with the initial data of `a` times the power series solution of
parity `j` is that multiple on the unit disc. -/
private theorem eqOn_const_mul_factorSeries {g : ℂ → ℂ} {a : ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0)
    (h0 : g 0 = a * factorSeries m lam c2 j 0)
    (h1 : deriv g 0 = a * deriv (factorSeries m lam c2 j) 0) :
    EqOn g (fun z ↦ a * factorSeries m lam c2 j z) (ball 0 1) := by
  refine isOpen_ball.eqOn_of_spheroidal_factor_equation (convex_ball 0 1).isPreconnected
    (mem_ball_self one_pos) hg.differentiableOn
    ((differentiableOn_factorSeries_ball m lam c2 j).const_mul a) (.of_forall hode) ?_ h0
    (by simpa using h1)
  filter_upwards [eventually_factorSeries_ode m lam c2 j] with z hz
  simp only [deriv_const_mul_field']
  linear_combination a * hz

/-- If an entire solution agrees on the unit disc with a nonzero multiple of the power series
solution of parity `j`, then that power series solution is entire. -/
private theorem differentiable_factorSeries_of_eqOn {g : ℂ → ℂ} {a : ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (ha : a ≠ 0)
    (h : EqOn g (fun z ↦ a * factorSeries m lam c2 j z) (ball 0 1)) :
    Differentiable ℂ (factorSeries m lam c2 j) := by
  rw [← factorEigenvalueFunction_eq_zero_iff, factorEigenvalueFunction_eq_zero_iff_exists_eqOn]
  -- `g` is `g(1)` times the regular solution on the disc `|z - 1| < 2`
  have hg1 := AnalyticOnNhd.eqOn_mul_factorRegular (fun z _ ↦ hg.analyticAt z)
    (convex_ball (1 : ℂ) 2).isPreconnected (mem_ball_self two_pos) subset_rfl (.of_forall hode)
  refine ⟨a⁻¹ * g 1, fun z hz ↦ ?_⟩
  have h1 : g z = g 1 * factorRegular m lam c2 z := hg1 (ball_subset_ball' (by norm_num) hz)
  have h2 : g z = a * factorSeries m lam c2 j z := h hz
  dsimp only
  rw [mul_assoc, ← h1, h2, inv_mul_cancel_left₀ ha]

/-- An entire solution with the initial data of `a` times the power series solution of parity `j`
is that multiple everywhere, and the power series solution is entire if `a ≠ 0`. -/
private theorem eq_const_mul_factorSeries {g : ℂ → ℂ} {a : ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0)
    (h0 : g 0 = a * factorSeries m lam c2 j 0)
    (h1 : deriv g 0 = a * deriv (factorSeries m lam c2 j) 0) :
    g = (fun z ↦ a * factorSeries m lam c2 j z) ∧
      (a ≠ 0 → Differentiable ℂ (factorSeries m lam c2 j)) := by
  have h := eqOn_const_mul_factorSeries hg hode h0 h1
  have hd : a ≠ 0 → Differentiable ℂ (factorSeries m lam c2 j) := fun ha ↦
    differentiable_factorSeries_of_eqOn hg hode ha h
  refine ⟨AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hg.analyticAt z) (fun z _ ↦ ?_)
    (h.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)), hd⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using analyticAt_const
  · exact ((hd ha).const_mul a).analyticAt z

/-- An even entire solution is `g(0)` times the even power series solution, and an odd one is
`g'(0)` times the odd power series solution. -/
private theorem eq_const_mul_factorSeries_of_even_or_odd {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    (deriv g 0 = 0 ∧ g = (fun z ↦ g 0 * factorSeries m lam c2 0 z) ∧
        (g 0 ≠ 0 → Differentiable ℂ (factorSeries m lam c2 0))) ∨
      (g 0 = 0 ∧ g = (fun z ↦ deriv g 0 * factorSeries m lam c2 1 z) ∧
        (deriv g 0 ≠ 0 → Differentiable ℂ (factorSeries m lam c2 1))) := by
  rcases hg.even_or_odd_of_spheroidal_factor_equation hode with he | ho
  · have hd : deriv g 0 = 0 := he.deriv_zero
    exact .inl ⟨hd, eq_const_mul_factorSeries hg hode (by simp) (by simp [hd])⟩
  · have h0 : g 0 = 0 := ho.map_zero
    exact .inr ⟨h0, eq_const_mul_factorSeries hg hode (by simp [h0]) (by simp)⟩

/-- **Entire solutions.** An entire solution `g` of the factor equation is
`g(0) g_0 + g'(0) g_1`, where `g_0` and `g_1` are the even and odd power series solutions. One of
the two coefficients vanishes by parity, and the series whose coefficient does not vanish is
entire. -/
theorem _root_.Differentiable.eq_factorSeries_of_spheroidal_factor_equation {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    g = fun z ↦ g 0 * factorSeries m lam c2 0 z + deriv g 0 * factorSeries m lam c2 1 z := by
  rcases eq_const_mul_factorSeries_of_even_or_odd hg hode with ⟨hd, he, -⟩ | ⟨h0, ho, -⟩
  · rw [hd]
    simpa using he
  · rw [h0]
    simpa using ho

/-- If an entire solution `g` has `g(0) ≠ 0`, the even power series solution is entire. -/
theorem _root_.Differentiable.differentiable_factorSeries_zero_of_spheroidal_factor_equation
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (h0 : g 0 ≠ 0) :
    Differentiable ℂ (factorSeries m lam c2 0) := by
  rcases eq_const_mul_factorSeries_of_even_or_odd hg hode with ⟨-, -, he⟩ | ⟨h0', -⟩
  · exact he h0
  · exact absurd h0' h0

/-- If an entire solution `g` has `g'(0) ≠ 0`, the odd power series solution is entire. -/
theorem _root_.Differentiable.differentiable_factorSeries_one_of_spheroidal_factor_equation
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (h1 : deriv g 0 ≠ 0) :
    Differentiable ℂ (factorSeries m lam c2 1) := by
  rcases eq_const_mul_factorSeries_of_even_or_odd hg hode with ⟨hd, -⟩ | ⟨-, -, ho⟩
  · exact absurd hd h1
  · exact ho h1

variable (m lam c2) in
/-- **The two power series solutions are never both entire.** -/
theorem not_differentiable_factorSeries_zero_and_one :
    ¬(Differentiable ℂ (factorSeries m lam c2 0) ∧ Differentiable ℂ (factorSeries m lam c2 1)) := by
  rw [← factorEigenvalueFunction_eq_zero_iff, ← factorEigenvalueFunction_eq_zero_iff, not_and_or]
  exact factorEigenvalueFunction_zero_ne_zero_or_one_ne_zero m lam c2

/-- **Simplicity.** If the power series solution of parity `j ∈ {0, 1}` is entire, then every
entire solution of the factor equation is a constant multiple of it. -/
theorem exists_eq_const_mul_factorSeries_of_spheroidal_factor_equation (hj : j < 2)
    (hf : Differentiable ℂ (factorSeries m lam c2 j)) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    ∃ a, g = fun z ↦ a * factorSeries m lam c2 j z := by
  have hnd := not_differentiable_factorSeries_zero_and_one m lam c2
  rcases eq_const_mul_factorSeries_of_even_or_odd hg hode with ⟨-, he, -⟩ | ⟨-, ho, -⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by lia
    · exact ⟨_, he⟩
    · -- an even entire solution is zero when the odd series is entire
      refine ⟨0, ?_⟩
      by_cases h0 : g 0 = 0
      · simpa [h0] using he
      · exact absurd ⟨hg.differentiable_factorSeries_zero_of_spheroidal_factor_equation hode h0,
          hf⟩ hnd
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by lia
    · -- an odd entire solution is zero when the even series is entire
      refine ⟨0, ?_⟩
      by_cases h1 : deriv g 0 = 0
      · simpa [h1] using ho
      · exact absurd ⟨hf,
          hg.differentiable_factorSeries_one_of_spheroidal_factor_equation hode h1⟩ hnd
    · exact ⟨_, ho⟩

/-! ### The spectrum -/

/-- The **spheroidal spectrum** of order `m` at `γ² = c2`: the set of real `λ` for which the
factor equation `(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0` has a
nonzero entire solution. These are the `λ` for which the spheroidal wave equation of order `m`
has a solution `(1 - x²) ^ (m / 2) g(x)` with `g` entire (DLMF §30.3(i)). -/
noncomputable def spheroidalSpectrum (m : ℕ) (c2 : ℝ) : Set ℝ :=
  {lam | ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g ≠ 0 ∧ ∀ z, (1 - z ^ 2) * deriv (deriv g) z -
    2 * (m + 1) * z * deriv g z + ((lam : ℂ) - m * (m + 1) + (c2 : ℂ) * (1 - z ^ 2)) * g z = 0}

/-- Membership in the spheroidal spectrum, unfolded. -/
theorem mem_spheroidalSpectrum_iff {m : ℕ} {lam c2 : ℝ} :
    lam ∈ spheroidalSpectrum m c2 ↔ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g ≠ 0 ∧
      ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
        ((lam : ℂ) - m * (m + 1) + (c2 : ℂ) * (1 - z ^ 2)) * g z = 0 :=
  Iff.rfl

/-- **The spectrum through the power series.** `λ` lies in the spheroidal spectrum if and only if
the even or the odd power series solution of the factor equation is entire. -/
theorem mem_spheroidalSpectrum_iff_differentiable_factorSeries {m : ℕ} {lam c2 : ℝ} :
    lam ∈ spheroidalSpectrum m c2 ↔ Differentiable ℂ (factorSeries m lam c2 0) ∨
      Differentiable ℂ (factorSeries m lam c2 1) := by
  rw [mem_spheroidalSpectrum_iff]
  constructor
  · rintro ⟨g, hg, hne, hode⟩
    by_cases h0 : g 0 = 0
    · by_cases h1 : deriv g 0 = 0
      · refine absurd ?_ hne
        rw [hg.eq_factorSeries_of_spheroidal_factor_equation hode, h0, h1]
        simp only [zero_mul, add_zero]
        rfl
      · exact .inr (hg.differentiable_factorSeries_one_of_spheroidal_factor_equation hode h1)
    · exact .inl (hg.differentiable_factorSeries_zero_of_spheroidal_factor_equation hode h0)
  · intro h
    obtain ⟨j, hj, hf⟩ : ∃ j, j < 2 ∧ Differentiable ℂ (factorSeries m lam c2 j) := by
      rcases h with h | h
      exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩]
    refine ⟨_, hf, fun h0 ↦ ?_, fun z ↦ AnalyticOnNhd.spheroidal_factor_equation_of_eventually
      (fun z _ ↦ hf.analyticAt z) isPreconnected_univ (mem_univ 0)
      (eventually_factorSeries_ode m lam c2 j) (mem_univ z)⟩
    -- the initial data `(1, 0)` or `(0, 1)` of the power series is not zero
    have h1 := factorSeries_zero (m := m) (lam := lam) (c2 := c2) (j := j)
    have h2 := deriv_factorSeries_zero (m := m) (lam := lam) (c2 := c2) (j := j)
    rw [h0] at h1 h2
    obtain rfl | rfl : j = 0 ∨ j = 1 := by lia
    · simp at h1
    · simp at h2

/-- **The spectrum through the eigenvalue functions.** `λ` lies in the spheroidal spectrum if and
only if `F_0(λ, γ²) = 0` or `F_1(λ, γ²) = 0`. -/
theorem mem_spheroidalSpectrum_iff_factorEigenvalueFunction_eq_zero {m : ℕ} {lam c2 : ℝ} :
    lam ∈ spheroidalSpectrum m c2 ↔ factorEigenvalueFunction m lam c2 0 = 0 ∨
      factorEigenvalueFunction m lam c2 1 = 0 := by
  simp only [mem_spheroidalSpectrum_iff_differentiable_factorSeries,
    factorEigenvalueFunction_eq_zero_iff]

end TauCeti
