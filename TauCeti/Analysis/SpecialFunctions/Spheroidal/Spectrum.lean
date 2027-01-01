/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Spheroidal.EigenvalueFunction
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.ODE.Wronskian

/-!
# Entire solutions of the spheroidal factor equation and the spheroidal spectrum

The substitution `w = (1 - z²) ^ (m / 2) g` in the spheroidal wave equation of order `m : ℕ`, with
eigenvalue parameter `λ` and `γ² = c2`, gives the factor equation

`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`.

The spheroidal eigenvalues are the real `λ` for which this equation has a nonzero entire solution
(DLMF §30.3(i)). This file defines that set, `TauCeti.spheroidalSpectrum m γ²`, and proves the
structural facts about entire solutions that do not need the spectral theory of a self-adjoint
operator.

* *Simplicity and parity.* Every entire solution is regular at `1`, and the solutions regular at
  `1` are proportional (`AnalyticOnNhd.exists_eqOn_const_mul_of_spheroidal_factor_equation`), so
  the entire solutions at a given `(λ, γ²)` form a space of dimension at most one. Since
  `z ↦ g(-z)` is again a solution, every entire solution is even or odd, and so it is a multiple of
  the power series solution `TauCeti.factorSeries m λ γ² j` of the matching parity, which is then
  entire.
* *The spectrum.* Consequently `λ` lies in the spectrum if and only if one of the two power series
  solutions is entire, if and only if one of the eigenvalue functions `F_0(λ, γ²)`, `F_1(λ, γ²)`
  vanishes. Since `F_0` and `F_1` have no common zero
  (`TauCeti.factorEigenvalueFunction_zero_ne_zero_or_one_ne_zero`), the two series are never entire
  at the same time, and at a point of the spectrum every entire solution is a multiple of the
  entire one.

## Main definitions

* `TauCeti.spheroidalSpectrum`: the set of real `λ` for which the factor equation with real `γ²`
  has a nonzero entire solution.

## Main results

* `Differentiable.even_or_odd_of_spheroidal_factor_equation`: an entire solution is even or odd.
* `DifferentiableOn.eqOn_mul_factorSeries_add_mul_factorSeries_of_spheroidal_factor_equation`,
  `Differentiable.eq_mul_factorSeries_add_mul_factorSeries_of_spheroidal_factor_equation`: a
  solution `g` on the unit disc, or an entire one, is `g(0) g_0 + g'(0) g_1`, in terms of the power
  series solutions `g_0`, `g_1`.
* `TauCeti.exists_differentiable_spheroidal_factor_equation_iff_differentiable_factorSeries`: for
  complex `λ` and `γ²`, a nonzero entire solution exists if and only if one of the two power series
  solutions is entire.
* `TauCeti.mem_spheroidalSpectrum_iff_differentiable_factorSeries`,
  `TauCeti.mem_spheroidalSpectrum_iff_factorEigenvalueFunction_eq_zero`: the spectrum in terms of
  the power series solutions and of the eigenvalue functions.
* `TauCeti.exists_eq_const_mul_factorSeries_of_spheroidal_factor_equation`: if the power series
  solution of parity `j` is entire, every entire solution is a multiple of it.
* `Differentiable.integral_mul_eq_zero_of_spheroidal_factor_equation`: entire solutions at
  distinct eigenvalues are orthogonal with weight `(1 - x²)^m`.
* `Differentiable.im_eq_zero_of_spheroidal_factor_equation`: for real `γ²`, a nonzero entire
  solution forces `λ` to be real.
* `TauCeti.spheroidalSpectrum_zero`: at `γ² = 0` the spectrum consists of `n (n + 1)` for `n ≥ m`.

## References

* NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/>, §30.2 and §30.3(i).
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §8.6.
-/

public section

open Filter Metric Set

open scoped ComplexConjugate Topology

namespace TauCeti

variable {m : ℕ} {lam c2 : ℂ}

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

/-- **Simplicity.** Two entire solutions `f`, `g` of the spheroidal factor equation satisfy
`f(1) g = g(1) f`. -/
theorem _root_.Differentiable.apply_one_mul_eq_of_spheroidal_factor_equation {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfode : ∀ z, (1 - z ^ 2) * deriv (deriv f) z - 2 * (m + 1) * z * deriv f z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * f z = 0)
    (hgode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (z : ℂ) :
    f 1 * g z = g 1 * f z := by
  by_cases hf0 : f = 0
  · simp [hf0]
  obtain ⟨a, ha⟩ := AnalyticOnNhd.exists_eqOn_const_mul_of_spheroidal_factor_equation
    (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hg.analyticAt z) isPreconnected_univ (mem_univ 1)
    (.of_forall hfode) (.of_forall hgode) (by simpa using Function.ne_iff.1 hf0)
  rw [ha (mem_univ z), ha (mem_univ 1)]
  ring

/-! ### Entire solutions and the power series solutions -/

variable {j : ℕ}

/-- **Solutions on the unit disc.** A solution `g` of the factor equation that is holomorphic on the
unit disc is `g(0) g_0 + g'(0) g_1` there, where `g_0` and `g_1` are the even and odd power series
solutions. It suffices to check the equation near `0`. -/
theorem
    _root_.DifferentiableOn.eqOn_mul_factorSeries_add_mul_factorSeries_of_spheroidal_factor_equation
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hode : ∀ᶠ z in 𝓝 0, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    EqOn g (fun z ↦ g 0 * factorSeries m lam c2 0 z + deriv g 0 * factorSeries m lam c2 1 z)
      (ball 0 1) := by
  have hf := differentiableOn_factorSeries_ball m lam c2
  have ha {z : ℂ} (hz : z ∈ ball 0 1) (j : ℕ) : AnalyticAt ℂ (factorSeries m lam c2 j) z :=
    (hf j).analyticAt (isOpen_ball.mem_nhds hz)
  have h0 := ha (mem_ball_self one_pos)
  refine isOpen_ball.eqOn_of_spheroidal_factor_equation (convex_ball 0 1).isPreconnected
    (mem_ball_self one_pos) hg (((hf 0).const_mul _).add ((hf 1).const_mul _)) hode ?_ (by simp) ?_
  · -- a linear combination of solutions is a solution
    filter_upwards [eventually_factorSeries_ode m lam c2 0, eventually_factorSeries_ode m lam c2 1,
      isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz0 hz1 hz
    have h2 (f : ℂ → ℂ) : deriv^[2] f = deriv (deriv f) := rfl
    have key := deriv_deriv_linearCombination_eq_zero (A := 1 - z ^ 2) (B := -(2 * (m + 1) * z))
      (C := lam - m * (m + 1) + c2 * (1 - z ^ 2)) (ha hz 0).contDiffAt (ha hz 1).contDiffAt
      (by rw [h2]; linear_combination hz0) (by rw [h2]; linear_combination hz1) (g 0) (deriv g 0)
    rw [h2] at key
    linear_combination key
  · rw [deriv_fun_add ((h0 0).differentiableAt.const_mul _) ((h0 1).differentiableAt.const_mul _)]
    simp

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

/-- An entire solution that agrees on the unit disc with `a` times the power series solution of
parity `j` is that multiple everywhere, and the power series solution is entire if `a ≠ 0`. -/
private theorem eq_const_mul_factorSeries {g : ℂ → ℂ} {a : ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0)
    (h : EqOn g (fun z ↦ a * factorSeries m lam c2 j z) (ball 0 1)) :
    g = (fun z ↦ a * factorSeries m lam c2 j z) ∧
      (a ≠ 0 → Differentiable ℂ (factorSeries m lam c2 j)) := by
  have hd : a ≠ 0 → Differentiable ℂ (factorSeries m lam c2 j) := fun ha ↦
    differentiable_factorSeries_of_eqOn hg hode ha h
  refine ⟨AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hg.analyticAt z) (fun z _ ↦ ?_)
    (h.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)), hd⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using analyticAt_const
  · exact ((hd ha).const_mul a).analyticAt z

/-- For every entire solution `g`, either `g'(0) = 0` and `g = g(0) g_0`, or `g(0) = 0` and
`g = g'(0) g_1`, where `g_0` and `g_1` are the even and odd power series solutions. In each case
the power series solution is entire if its coefficient is nonzero. -/
private theorem eq_const_mul_factorSeries_of_even_or_odd {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    (deriv g 0 = 0 ∧ g = (fun z ↦ g 0 * factorSeries m lam c2 0 z) ∧
        (g 0 ≠ 0 → Differentiable ℂ (factorSeries m lam c2 0))) ∨
      (g 0 = 0 ∧ g = (fun z ↦ deriv g 0 * factorSeries m lam c2 1 z) ∧
        (deriv g 0 ≠ 0 → Differentiable ℂ (factorSeries m lam c2 1))) := by
  have h := hg.differentiableOn
    |>.eqOn_mul_factorSeries_add_mul_factorSeries_of_spheroidal_factor_equation (.of_forall hode)
  rcases hg.even_or_odd_of_spheroidal_factor_equation hode with he | ho
  · have hd : deriv g 0 = 0 := he.deriv_zero
    exact .inl ⟨hd, eq_const_mul_factorSeries hg hode (by simpa [hd] using h)⟩
  · have h0 : g 0 = 0 := ho.map_zero
    exact .inr ⟨h0, eq_const_mul_factorSeries hg hode (by simpa [h0] using h)⟩

/-- **Parity of the entire solutions.** Every entire solution of the spheroidal factor equation is
a multiple of the even (`j = 0`) or of the odd (`j = 1`) power series solution
`TauCeti.factorSeries`. -/
theorem _root_.Differentiable.exists_eq_mul_factorSeries {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    ∃ j < 2, ∃ a, g = fun z ↦ a * factorSeries m lam c2 j z := by
  rcases eq_const_mul_factorSeries_of_even_or_odd hg hode with ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact ⟨0, by decide, g 0, h⟩
  · exact ⟨1, by decide, deriv g 0, h⟩

/-- **Entire solutions.** An entire solution `g` of the factor equation is
`g(0) g_0 + g'(0) g_1`, where `g_0` and `g_1` are the even and odd power series solutions. -/
theorem _root_.Differentiable.eq_mul_factorSeries_add_mul_factorSeries_of_spheroidal_factor_equation
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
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

/-- **Simplicity.** If the power series solution of parity `j ∈ {0, 1}` is entire, then every
entire solution of the factor equation is a constant multiple of it. -/
theorem exists_eq_const_mul_factorSeries_of_spheroidal_factor_equation (hj : j < 2)
    (hf : Differentiable ℂ (factorSeries m lam c2 j)) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    ∃ a, g = fun z ↦ a * factorSeries m lam c2 j z := by
  obtain ⟨a, ha⟩ := AnalyticOnNhd.exists_eqOn_const_mul_of_spheroidal_factor_equation
    (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hg.analyticAt z) isPreconnected_univ (mem_univ 1)
    (.of_forall (factorSeries_ode_of_differentiable hf)) (.of_forall hode)
    (by simpa using Function.ne_iff.1 (factorSeries_ne_zero m lam c2 hj))
  exact ⟨a, funext fun z ↦ ha (mem_univ z)⟩

/-- **Existence of entire solutions.** The factor equation has a nonzero entire solution if and only
if the even or the odd power series solution is entire. -/
theorem exists_differentiable_spheroidal_factor_equation_iff_differentiable_factorSeries :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g ≠ 0 ∧
      ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
        (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) ↔
      Differentiable ℂ (factorSeries m lam c2 0) ∨ Differentiable ℂ (factorSeries m lam c2 1) := by
  constructor
  · rintro ⟨g, hg, hne, hode⟩
    by_cases h0 : g 0 = 0
    · refine .inr (hg.differentiable_factorSeries_one_of_spheroidal_factor_equation hode
        fun h1 ↦ hne ?_)
      rw [hg.eq_mul_factorSeries_add_mul_factorSeries_of_spheroidal_factor_equation hode, h0, h1]
      simp [funext_iff]
    · exact .inl (hg.differentiable_factorSeries_zero_of_spheroidal_factor_equation hode h0)
  · rintro (h | h)
    all_goals
      exact ⟨_, h, factorSeries_ne_zero m lam c2 (by norm_num),
        factorSeries_ode_of_differentiable h⟩

/-! ### The spectrum -/

/-- The **spheroidal spectrum** of order `m` at `γ² = c2`: the set of real `λ` for which the
factor equation `(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0` has a
nonzero entire solution. These are the `λ` for which the spheroidal wave equation of order `m`
has a nonzero solution `(1 - x²) ^ (m / 2) g(x)` with `g` entire (DLMF §30.3(i)). -/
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
  rw [mem_spheroidalSpectrum_iff,
    exists_differentiable_spheroidal_factor_equation_iff_differentiable_factorSeries]

/-- **The spectrum through the eigenvalue functions.** `λ` lies in the spheroidal spectrum if and
only if `F_0(λ, γ²) = 0` or `F_1(λ, γ²) = 0`. -/
theorem mem_spheroidalSpectrum_iff_factorEigenvalueFunction_eq_zero {m : ℕ} {lam c2 : ℝ} :
    lam ∈ spheroidalSpectrum m c2 ↔ factorEigenvalueFunction m lam c2 0 = 0 ∨
      factorEigenvalueFunction m lam c2 1 = 0 := by
  simp only [mem_spheroidalSpectrum_iff_differentiable_factorSeries,
    factorEigenvalueFunction_eq_zero_iff]

/-- For `λ` in the spheroidal spectrum, one of the two power series solutions
`TauCeti.factorSeries`, the even (`j = 0`) or the odd one (`j = 1`), is entire, and the entire
solutions of the spheroidal factor equation are its multiples. -/
theorem exists_forall_eq_mul_factorSeries {c2 lam : ℝ} (hlam : lam ∈ spheroidalSpectrum m c2) :
    ∃ j < 2, Differentiable ℂ (factorSeries m lam c2 j) ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
        (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) →
      ∃ a, g = fun z ↦ a * factorSeries m lam c2 j z := by
  have hex : ∃ j < 2, Differentiable ℂ (factorSeries m lam c2 j) := by
    rcases mem_spheroidalSpectrum_iff_differentiable_factorSeries.1 hlam with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨j, hj, h⟩ := hex
  exact ⟨j, hj, h, fun _ hg hode ↦
    exists_eq_const_mul_factorSeries_of_spheroidal_factor_equation hj h hg hode⟩

/-! ### Orthogonality and reality -/

/-- **Orthogonality.** Entire solutions `f`, `g` of the spheroidal factor equation with the same `m`
and `γ²` and different `λ` satisfy `∫₋₁¹ (1 - x²) ^ m f(x) g(x) dx = 0`. -/
theorem _root_.Differentiable.integral_mul_eq_zero_of_spheroidal_factor_equation
    {lam₁ lam₂ : ℂ} {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfode : ∀ z, (1 - z ^ 2) * deriv (deriv f) z - 2 * (m + 1) * z * deriv f z +
      (lam₁ - m * (m + 1) + c2 * (1 - z ^ 2)) * f z = 0)
    (hgode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam₂ - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (hne : lam₁ ≠ lam₂) :
    ∫ x in (-1 : ℝ)..1, (1 - (x : ℂ) ^ 2) ^ m * (f x * g x) = 0 := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  -- Lagrange's identity for the equation multiplied by `(1 - z²) ^ m`.
  have hW (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) ^ (m + 1) *
      (f t * deriv g t - deriv f t * g t))
      ((lam₁ - lam₂) * ((1 - (x : ℂ) ^ 2) ^ m * (f x * g x))) x := by
    have hp : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ (m + 1))
        (-(2 * (m + 1) * x * (1 - (x : ℂ) ^ 2) ^ m)) (x : ℂ) :=
      (((hasDerivAt_pow 2 (x : ℂ)).const_sub 1).fun_pow (m + 1)).congr_deriv (by
        push_cast
        ring)
    have h := hasDerivAt_mul_wronskian_of_sturmLiouville (𝕜 := ℂ)
      (q₁ := (lam₁ - m * (m + 1) + c2 * (1 - (x : ℂ) ^ 2)) * (1 - (x : ℂ) ^ 2) ^ m)
      (q₂ := (lam₂ - m * (m + 1) + c2 * (1 - (x : ℂ) ^ 2)) * (1 - (x : ℂ) ^ 2) ^ m) hp
      (hf x) (hf.deriv x) (hg x) (hg.deriv x)
      (by linear_combination (1 - (x : ℂ) ^ 2) ^ m * hfode x)
      (by linear_combination (1 - (x : ℂ) ^ 2) ^ m * hgode x)
    exact h.comp_ofReal.congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun x _ ↦ hW x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  refine (mul_eq_zero.1 (hint.trans ?_)).resolve_left (sub_ne_zero.2 hne)
  simp

/-- **Reality of the eigenvalues.** If the spheroidal factor equation with real `γ²` has a nonzero
entire solution, then `λ` is real. -/
theorem _root_.Differentiable.im_eq_zero_of_spheroidal_factor_equation {c2 : ℝ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (hg0 : g ≠ 0) : lam.im = 0 := by
  by_contra him
  have hconj : Differentiable ℂ (conj ∘ g ∘ conj) := fun z ↦
    differentiableAt_conj_conj_iff.2 (hg _)
  -- `conj (g (conj z))` is an entire solution for `conj λ`, so orthogonality applies.
  have horth := hg.integral_mul_eq_zero_of_spheroidal_factor_equation (lam₂ := conj lam) hconj hode
    (fun z ↦ ?_) (fun h ↦ him (Complex.conj_eq_iff_im.1 h.symm))
  · have hcont := hg.continuous
    have hreal : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * ‖g x‖ ^ 2 = 0 := by
      refine Complex.ofReal_injective ?_
      rw [← intervalIntegral.integral_ofReal, Complex.ofReal_zero, ← horth]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [Complex.mul_conj']
    -- The integrand is positive at a point near `1`, since `g 1 ≠ 0`.
    have hnear : ∀ᶠ x : ℝ in 𝓝[<] 1, g x ≠ 0 ∧ x ∈ Ioo (-1 : ℝ) 1 := by
      refine .and (nhdsWithin_le_nhds (ContinuousAt.eventually_ne
        (g := fun x : ℝ ↦ g x) (by fun_prop) ?_)) (Ioo_mem_nhdsLT (by norm_num))
      intro h1
      apply hg0
      exact funext fun z ↦
        (AnalyticOnNhd.eqOn_zero_of_spheroidal_factor_equation_of_apply_one_eq_zero
          (fun z _ ↦ hg.analyticAt z) isPreconnected_univ (mem_univ 1) (.of_forall hode)
          (by simpa using h1)) (mem_univ z)
    obtain ⟨x, hgx, hx⟩ := hnear.exists
    refine (intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun y hy ↦ ?_)
      ⟨x, Ioo_subset_Icc_self hx, ?_⟩).ne' hreal
    · have : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      positivity
    · have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  · have h := congrArg conj (hode (conj z))
    simpa [deriv_conj_conj, Complex.conj_ofNat] using h

/-! ### The spectrum for `γ² = 0` -/

/-- If a multiple of the power series `TauCeti.factorSeries` agrees near `0` with an entire
function, then the multiple converges to that function in the whole plane. -/
private theorem hasSum_mul_factorCoeff_of_eventuallyEq {j : ℕ} {g : ℂ → ℂ} {a : ℂ}
    (hg : Differentiable ℂ g) (h : g =ᶠ[𝓝 0] fun z ↦ a * factorSeries m lam c2 j z) (z : ℂ) :
    HasSum (fun k ↦ a * (factorCoeff m lam c2 j k * z ^ k)) (g z) := by
  have hp := (((hasFPowerSeriesOnBall_factorSeries m lam c2 j).hasFPowerSeriesAt.const_smul
    (c := a)).congr h.symm).hasFPowerSeriesOnBall_of_differentiableOn (r := ⊤)
    hg.differentiableOn ENNReal.zero_lt_top
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm, mul_left_comm] using
    hp.hasSum (y := z) (by simp)

/-- The recurrence of the coefficients for `γ² = 0`. -/
private theorem factorCoeff_add_two_of_zero (j k : ℕ) :
    ((k : ℂ) + 1) * (k + 2) * factorCoeff m lam 0 j (k + 2) =
      ((m + k) * (m + k + 1) - lam) * factorCoeff m lam 0 j k := by
  simpa using factorCoeff_add_two m lam 0 j k

/-- The recurrence of the norms of the coefficients for `γ² = 0`. -/
private theorem norm_factorCoeff_add_two_of_zero (j k : ℕ) :
    ((k : ℝ) + 1) * (k + 2) * ‖factorCoeff m lam 0 j (k + 2)‖ =
      ‖(m + k) * (m + k + 1) - lam‖ * ‖factorCoeff m lam 0 j k‖ := by
  have hleft : ‖((k : ℂ) + 1) * (k + 2)‖ = ((k : ℝ) + 1) * (k + 2) := by
    exact_mod_cast Complex.norm_natCast ((k + 1) * (k + 2))
  rw [← hleft, ← norm_mul, ← norm_mul, factorCoeff_add_two_of_zero]

/-- For `γ² = 0` and `λ = (m + n) (m + n + 1)` the power series solution with the parity of `n` is a
polynomial: its coefficients with index greater than `n` vanish. -/
private theorem factorCoeff_eq_zero_of_lt {n k : ℕ} (hk : n < k) :
    factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) k = 0 := by
  rcases Nat.even_or_odd (k + n % 2) with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, k = n + 2 * i + 2 := ⟨(k - n) / 2 - 1, by grind⟩
    clear hk h
    have hstep (i : ℕ) (h : ((m + (n + 2 * i : ℕ)) * (m + (n + 2 * i : ℕ) + 1) -
        ((m : ℂ) + n) * (m + n + 1)) *
          factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) (n + 2 * i) = 0) :
        factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) (n + 2 * i + 2) = 0 := by
      rw [← factorCoeff_add_two_of_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast (by positivity :
        (n + 2 * i + 1) * (n + 2 * i + 2) ≠ 0))
    induction i with
    | zero => exact hstep 0 (by simp)
    | succ i ih => exact hstep (i + 1) (mul_eq_zero_of_right _ ih)
  · exact factorCoeff_eq_zero_of_odd_add h

/-- For `γ² = 0`, if a power series solution with `j < 2` is entire, then `λ = (m + k) (m + k + 1)`
for some `k`. -/
private theorem exists_eq_of_differentiable_factorSeries_zero {j : ℕ} (hj : j < 2)
    (h : Differentiable ℂ (factorSeries m lam 0 j)) : ∃ k : ℕ, lam = (m + k) * (m + k + 1) := by
  by_contra! hne
  -- By convergence at `z = 2` the terms `u i = ‖g_{j + 2 i}‖ 2 ^ (j + 2 i)` tend to `0`; by the
  -- recurrence they do not vanish and are eventually nondecreasing.
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i = ‖factorCoeff m lam 0 j (j + 2 * i)‖ * 2 ^ (j + 2 * i) :=
    ⟨_, fun _ ↦ rfl⟩
  have hlim : Tendsto u atTop (𝓝 0) := by
    have hsum := (hasSum_mul_factorCoeff_of_eventuallyEq (a := 1) h
      (.of_forall fun z ↦ (one_mul _).symm) 2).summable.tendsto_atTop_zero.norm
    have hcomp := hsum.comp (tendsto_atTop_mono (fun i ↦ (by lia : i ≤ j + 2 * i)) tendsto_id)
    simpa [funext hu, Function.comp_def] using hcomp
  have hrec (i : ℕ) : (((j + 2 * i : ℕ) : ℝ) + 1) * ((j + 2 * i : ℕ) + 2) * u (i + 1) =
      4 * ‖((m + (j + 2 * i : ℕ)) * (m + (j + 2 * i : ℕ) + 1) - lam : ℂ)‖ * u i := by
    rw [hu, hu, mul_add 2 i 1, mul_one, ← add_assoc, pow_add 2 (j + 2 * i) 2]
    linear_combination 4 * 2 ^ (j + 2 * i) *
      norm_factorCoeff_add_two_of_zero (m := m) (lam := lam) j (j + 2 * i)
  have hpos (i : ℕ) : 0 < u i := by
    induction i with
    | zero =>
      rw [hu]
      interval_cases j <;> simp
    | succ i ih =>
      have hM := norm_pos_iff.2 (sub_ne_zero.2 (hne (j + 2 * i)).symm)
      exact pos_of_mul_pos_right ((by positivity : (0 : ℝ) < _).trans_eq (hrec i).symm)
        (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖lam‖ + 1)
  have hmono (i : ℕ) (hi : N ≤ i) : u i ≤ u (i + 1) := by
    refine le_of_mul_le_mul_left (le_of_le_of_eq ?_ (hrec i).symm)
      (by positivity : (0 : ℝ) < ((j + 2 * i : ℕ) + 1) * ((j + 2 * i : ℕ) + 2))
    refine mul_le_mul_of_nonneg_right ?_ (hpos i).le
    have hk : 2 * ‖lam‖ + 1 ≤ (j + 2 * i : ℕ) := hN.trans (by exact_mod_cast (by lia))
    generalize j + 2 * i = k at hk ⊢
    have hM : ‖((m + k) * (m + k + 1) : ℂ)‖ = ((m : ℝ) + k) * (m + k + 1) := by
      exact_mod_cast Complex.norm_natCast ((m + k) * (m + k + 1))
    have hsub := norm_sub_norm_le ((m + k) * (m + k + 1) : ℂ) lam
    rw [hM] at hsub
    have := norm_nonneg lam
    nlinarith [m.cast_nonneg (α := ℝ), mul_nonneg m.cast_nonneg (k.cast_nonneg (α := ℝ))]
  exact (hpos N).not_ge (ge_of_tendsto hlim (eventually_atTop.2 ⟨N, fun i hi ↦
    monotoneOn_nat_Ici_of_le_succ hmono self_mem_Ici hi hi⟩))

/-- **The spectrum for `γ² = 0`** consists of the numbers `n (n + 1)` with `n ≥ m`, here written
with `n = m + k`. -/
theorem spheroidalSpectrum_zero (m : ℕ) :
    spheroidalSpectrum m 0 = range fun k : ℕ ↦ ((m + k) * (m + k + 1) : ℝ) := by
  ext lam
  constructor
  · intro hlam
    obtain ⟨j, hj, h, _⟩ := exists_forall_eq_mul_factorSeries hlam
    rw [Complex.ofReal_zero] at h
    obtain ⟨k, hk⟩ := exists_eq_of_differentiable_factorSeries_zero hj h
    exact ⟨k, by exact_mod_cast hk.symm⟩
  · rintro ⟨n, rfl⟩
    rw [mem_spheroidalSpectrum_iff_differentiable_factorSeries, Complex.ofReal_zero]
    suffices Differentiable ℂ (factorSeries m (↑((m + n) * (m + n + 1) : ℝ)) 0 (n % 2)) by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact Or.inl (h ▸ this)
      · exact Or.inr (h ▸ this)
    have h : factorSeries m ((m + n) * (m + n + 1)) 0 (n % 2) = fun z ↦
        ∑ k ∈ Finset.range (n + 1), factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) k * z ^ k := by
      funext z
      rw [factorSeries_def, tsum_eq_sum fun k hk ↦ ?_]
      rw [factorCoeff_eq_zero_of_lt (by simpa using hk), zero_mul]
    push_cast
    rw [h]
    fun_prop

end TauCeti
