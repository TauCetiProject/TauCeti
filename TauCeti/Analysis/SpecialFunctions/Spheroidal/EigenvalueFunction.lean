/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
public import TauCeti.Analysis.SpecialFunctions.Spheroidal.Factor.Equation
public import TauCeti.Analysis.SpecialFunctions.Spheroidal.Factor.Series
public import TauCeti.Analysis.SpecialFunctions.Spheroidal.RegularSolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Analytic.BoundaryExtension
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.ODE.Wronskian

/-!
# The eigenvalue functions of the spheroidal equation

The substitution `w = (1 - z²) ^ (m / 2) g` in the spheroidal wave equation of order `m : ℕ`, with
eigenvalue parameter `λ` and `γ² = c2`, gives the factor equation

`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`.

Let `g_j` be its power series solution of parity `j` at `0` (`TauCeti.factorSeries`), and let `h` be
its solution with `h(1) = 1` that is analytic at the singular point `1` (`TauCeti.factorRegular`).
The eigenvalue function `F_j(λ, γ²)` is the value at `z = 0` of
`(1 - z²) ^ (m + 1) (g_j h' - g_j' h)`. By Abel's identity this expression does not depend on `z` in
the unit disc. It is an entire function of `(λ, γ²)`, and it vanishes exactly when the power series
`g_j` is an entire function. Hence, for `j = 0` and `j = 1`, the zeros of `λ ↦ F_j(λ, γ²)` are the
parameters `λ` for which the factor equation has a nonzero entire solution of parity `j`. For
`j ≥ 2` both `g_j` and `F_j` are identically zero.

If `F_j = 0`, then `g_j` is a multiple of `h`, so it extends analytically across `1`, and by parity
across `-1`. At all other points a solution of the factor equation extends by the theory of ordinary
points. So the power series has no singular point on its circle of convergence, and its radius of
convergence is infinite.

## Main definitions

* `TauCeti.factorEigenvalueFunction`: the function `F_j(λ, γ²)`.

## Main results

* `TauCeti.factorEigenvalueFunction_zero`, `TauCeti.factorEigenvalueFunction_one`:
  `F_0 = h'(0)` and `F_1 = -h(0)`.
* `TauCeti.factorEigenvalueFunction_zero_ne_zero_or_one_ne_zero`: `F_0` and `F_1` have no common
  zero.
* `TauCeti.mul_wronskian_factorSeries_factorRegular`: `(1 - z²) ^ (m + 1) (g_j h' - g_j' h) = F_j`
  in the unit disc.
* `TauCeti.differentiable_factorEigenvalueFunction`: `F_j` is entire in `(λ, γ²)`.
* `TauCeti.factorEigenvalueFunction_eq_zero_iff_exists_eqOn`: `F_j = 0` if and only if `g_j` is a
  multiple of `h` in the unit disc.
* `TauCeti.factorSeries_ode_of_differentiable`: if `g_j` is entire, it solves the factor equation
  everywhere.
* `TauCeti.factorEigenvalueFunction_eq_zero_iff`: `F_j = 0` if and only if `g_j` is entire.

## References

* NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/>, §30.3(i).
-/

public section

open Filter Metric Set

open scoped Topology ENNReal

namespace TauCeti

/-- The eigenvalue function `F_j(λ, γ²)` of the spheroidal factor equation
`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`, with `lam = λ` and
`c2 = γ²`: the Wronskian `g_j h' - g_j' h` at `0` of the power series solution
`g_j = TauCeti.factorSeries m lam c2 j` and the solution `h = TauCeti.factorRegular m lam c2` that
is regular at `1`. -/
noncomputable def factorEigenvalueFunction (m : ℕ) (lam c2 : ℂ) (j : ℕ) : ℂ :=
  derivWronskian ![factorSeries m lam c2 j, factorRegular m lam c2] 0

variable (m : ℕ) (lam c2 : ℂ) (j : ℕ)

/-- The defining formula of `TauCeti.factorEigenvalueFunction`. -/
theorem factorEigenvalueFunction_def :
    factorEigenvalueFunction m lam c2 j =
      factorSeries m lam c2 j 0 * deriv (factorRegular m lam c2) 0 -
        deriv (factorSeries m lam c2 j) 0 * factorRegular m lam c2 0 := by
  rw [factorEigenvalueFunction, derivWronskian_fin_two]
  rfl

/-- The eigenvalue function of even parity is `h'(0)`. -/
@[simp]
theorem factorEigenvalueFunction_zero :
    factorEigenvalueFunction m lam c2 0 = deriv (factorRegular m lam c2) 0 := by
  simp [factorEigenvalueFunction_def]

/-- The eigenvalue function of odd parity is `-h(0)`. -/
@[simp]
theorem factorEigenvalueFunction_one :
    factorEigenvalueFunction m lam c2 1 = -factorRegular m lam c2 0 := by
  simp [factorEigenvalueFunction_def]

/-- For `j ≥ 2` the eigenvalue function is zero, since the power series is zero. -/
@[simp]
theorem factorEigenvalueFunction_add_two :
    factorEigenvalueFunction m lam c2 (j + 2) = 0 := by
  simp [factorEigenvalueFunction_def]

/-! ### Dependence on the parameters -/

/-- **The eigenvalue functions are entire** in the two variables `(λ, γ²)`. -/
theorem differentiable_factorEigenvalueFunction :
    Differentiable ℂ fun p : ℂ × ℂ ↦ factorEigenvalueFunction m p.1 p.2 j := by
  intro p
  have h1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ factorRegular m q.1.1 q.1.2 q.2) (p, 0) :=
    (analyticOnNhd_factorRegular m (p.1, p.2, 0) (by simp)).comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  have h2 := h1.deriv_snd.curry_left.differentiableAt
  have h3 := h1.curry_left.differentiableAt
  simp only [factorEigenvalueFunction_def, factorSeries_zero, deriv_factorSeries_zero]
  exact (h2.const_mul _).sub (h3.const_mul _)

/-! ### Proportionality of the two solutions -/

variable {m lam c2 j}

/-- The unit disc lies in the disc `|z - 1| < 2`. -/
private theorem ball_zero_one_subset : ball (0 : ℂ) 1 ⊆ ball 1 2 :=
  ball_subset_ball' (by norm_num)

variable (m lam c2) in
/-- **The two eigenvalue functions have no common zero**: the solution regular at `1` and its
derivative do not both vanish at `0`. -/
theorem factorEigenvalueFunction_zero_ne_zero_or_one_ne_zero :
    factorEigenvalueFunction m lam c2 0 ≠ 0 ∨ factorEigenvalueFunction m lam c2 1 ≠ 0 := by
  rw [factorEigenvalueFunction_zero, factorEigenvalueFunction_one, neg_ne_zero, ← not_and_or]
  rintro ⟨h1, h0⟩
  have h := isOpen_ball.eqOn_of_spheroidal_factor_equation (g₂ := fun _ ↦ 0)
    (convex_ball 1 2).isPreconnected
    (by simp) (analyticOnNhd_factorRegular_ball m lam c2).differentiableOn
    (differentiableOn_const 0) (eventually_factorRegular_ode m lam c2) (by simp) h0
    (by simpa using h1) (mem_ball_self two_pos)
  simp at h

/-- **Abel's identity.** In the unit disc `(1 - z²) ^ (m + 1)` times the Wronskian of the power
series solution and the solution regular at `1` is constant, equal to the eigenvalue function. -/
theorem mul_wronskian_factorSeries_factorRegular {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z ^ 2) ^ (m + 1) * (factorSeries m lam c2 j z * deriv (factorRegular m lam c2) z -
      deriv (factorSeries m lam c2 j) z * factorRegular m lam c2 z) =
      factorEigenvalueFunction m lam c2 j := by
  have hf := differentiableOn_factorSeries_ball m lam c2 j
  have hg := (analyticOnNhd_factorRegular_ball m lam c2).differentiableOn.mono ball_zero_one_subset
  have h := mul_wronskian_eq_of_sturmLiouville (p := fun z : ℂ ↦ (1 - z ^ 2) ^ (m + 1))
    (p' := fun z ↦ (1 - z ^ 2) ^ m * (-(2 * (m + 1) * z)))
    (q := fun z ↦ (1 - z ^ 2) ^ m * (lam - m * (m + 1) + c2 * (1 - z ^ 2))) isOpen_ball
    (convex_ball 0 1).isPreconnected (fun z _ ↦ ?_) hf (hf.deriv isOpen_ball) hg
    (hg.deriv isOpen_ball) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (mem_ball_zero_iff.2 hz)
    (mem_ball_self one_pos)
  · simpa [factorEigenvalueFunction_def] using h
  · convert ((hasDerivAt_pow 2 z).const_sub 1).fun_pow (m + 1) using 1
    push_cast
    ring
  · linear_combination (1 - z ^ 2) ^ m * factorSeries_ode (m := m) (lam := lam) (c2 := c2) (j := j)
      (mem_ball_zero_iff.1 hz)
  · linear_combination (1 - z ^ 2) ^ m * factorRegular_ode (m := m) (lam := lam) (c2 := c2)
      (mem_ball_iff_norm.1 (ball_zero_one_subset hz))

/-- **Proportionality.** The eigenvalue function vanishes if and only if the power series solution
is a multiple of the solution regular at `1` in the unit disc. -/
theorem factorEigenvalueFunction_eq_zero_iff_exists_eqOn :
    factorEigenvalueFunction m lam c2 j = 0 ↔
      ∃ c, EqOn (factorSeries m lam c2 j) (fun z ↦ c * factorRegular m lam c2 z) (ball 0 1) := by
  have hball := ball_mem_nhds (0 : ℂ) one_pos
  have hh := (analyticOnNhd_factorRegular_ball m lam c2).mono ball_zero_one_subset
  constructor
  · intro h
    obtain ⟨c, hc, hc'⟩ : ∃ c, factorSeries m lam c2 j 0 = c * factorRegular m lam c2 0 ∧
        deriv (factorSeries m lam c2 j) 0 = c * deriv (factorRegular m lam c2) 0 := by
      rw [factorEigenvalueFunction_def] at h
      rcases factorEigenvalueFunction_zero_ne_zero_or_one_ne_zero m lam c2 with h1 | h0
      · rw [factorEigenvalueFunction_zero] at h1
        refine ⟨deriv (factorSeries m lam c2 j) 0 / deriv (factorRegular m lam c2) 0, ?_, ?_⟩
        · field_simp
          linear_combination h
        · field_simp
      · rw [factorEigenvalueFunction_one, neg_ne_zero] at h0
        refine ⟨factorSeries m lam c2 j 0 / factorRegular m lam c2 0, ?_, ?_⟩
        · field_simp
        · field_simp
          linear_combination -h
    refine ⟨c, isOpen_ball.eqOn_of_spheroidal_factor_equation (convex_ball 0 1).isPreconnected
      (mem_ball_self one_pos) (differentiableOn_factorSeries_ball m lam c2 j)
      (hh.differentiableOn.const_mul c) (eventually_factorSeries_ode m lam c2 j) ?_ hc
      (by simpa using hc')⟩
    filter_upwards [eventually_factorRegular_ode m lam c2] with z hz
    simp only [deriv_const_mul_field']
    linear_combination c * hz
  · rintro ⟨c, hc⟩
    have hd := (hc.eventuallyEq_of_mem hball).deriv_eq
    rw [deriv_const_mul_field'] at hd
    rw [factorEigenvalueFunction_def, hd, hc (mem_ball_self one_pos)]
    ring

/-! ### Entire power series -/

/-- If the power series solution is a multiple of the regular solution in the unit disc, then it
extends analytically across every point of the unit circle. At the points inside and outside the
circle the statement is trivial. -/
private theorem exists_analyticAt_of_eqOn_mul_factorRegular {c ζ : ℂ}
    (hc : EqOn (factorSeries m lam c2 j) (fun z ↦ c * factorRegular m lam c2 z) (ball 0 1)) :
    ∃ g, AnalyticAt ℂ g ζ ∧ g =ᶠ[𝓝[ball 0 1] ζ] factorSeries m lam c2 j := by
  by_cases h1 : ζ ∈ ball 1 2
  · exact ⟨fun z ↦ c * factorRegular m lam c2 z,
      analyticAt_const.mul (analyticOnNhd_factorRegular_ball m lam c2 ζ h1),
      hc.symm.eventuallyEq_of_mem self_mem_nhdsWithin⟩
  by_cases h2 : -ζ ∈ ball 1 2
  · refine ⟨fun z ↦ (-1) ^ j * (c * factorRegular m lam c2 (-z)), analyticAt_const.mul
      (analyticAt_const.mul ((analyticOnNhd_factorRegular_ball m lam c2 _ h2).comp_of_eq
        analyticAt_id.neg rfl)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hcz : factorSeries m lam c2 j (-z) = c * factorRegular m lam c2 (-z) :=
      hc (by simpa using hz)
    rw [← hcz, ← factorSeries_neg, neg_neg]
  · -- the two discs `|z ∓ 1| < 2` cover the closed unit disc
    refine ⟨0, analyticAt_const, ?_⟩
    have hζ : ζ ∉ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
      rw [mem_ball_iff_norm, not_lt] at h1 h2
      rw [← neg_add', norm_neg] at h2
      have := parallelogram_law_with_norm ℂ ζ 1
      rw [norm_one] at this
      intro h
      nlinarith [norm_nonneg ζ]
    rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hζ]
    exact eventually_bot

/-- If the power series solution of parity `j` is entire, it solves the factor equation
everywhere. -/
theorem factorSeries_ode_of_differentiable (hf : Differentiable ℂ (factorSeries m lam c2 j))
    (z : ℂ) :
    (1 - z ^ 2) * deriv (deriv (factorSeries m lam c2 j)) z -
        2 * (m + 1) * z * deriv (factorSeries m lam c2 j) z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * factorSeries m lam c2 j z = 0 :=
  AnalyticOnNhd.spheroidal_factor_equation_of_eventually (fun z _ ↦ hf.analyticAt z)
    isPreconnected_univ (mem_univ 0) (eventually_factorSeries_ode m lam c2 j) (mem_univ z)

/-- **The zeros of the eigenvalue functions.** The eigenvalue function `F_j(λ, γ²)` vanishes if and
only if the power series solution of parity `j` is an entire function. For `j ≥ 2` both statements
are true, since both functions are zero. -/
theorem factorEigenvalueFunction_eq_zero_iff :
    factorEigenvalueFunction m lam c2 j = 0 ↔ Differentiable ℂ (factorSeries m lam c2 j) := by
  rw [factorEigenvalueFunction_eq_zero_iff_exists_eqOn]
  constructor
  · rintro ⟨c, hc⟩
    set p := FormalMultilinearSeries.ofScalars ℂ (factorCoeff m lam c2 j)
    have hp1 : 1 ≤ p.radius := (hasFPowerSeriesOnBall_factorSeries m lam c2 j).r_le
    have hf : HasFPowerSeriesOnBall (factorSeries m lam c2 j) p 0 p.radius := by
      simpa only [← factorSeries_def] using
        hasFPowerSeriesOnBall_tsum_mul_pow _ (one_pos.trans_le hp1) le_rfl
    suffices h : p.radius = ⊤ by
      simpa [h, differentiableOn_univ] using hf.differentiableOn
    by_contra hR
    let R := p.radius.toNNReal
    have hR : (R : ℝ≥0∞) = p.radius := ENNReal.coe_toNNReal hR
    rw [← hR] at hf
    refine (hf.lt_radius_of_forall_sphere fun ζ hζ ↦ ?_).ne hR
    rw [mem_sphere_zero_iff_norm] at hζ
    have hfa : AnalyticOnNhd ℂ (factorSeries m lam c2 j) (ball 0 R) := by
      simpa using hf.analyticOnNhd
    by_cases h1 : 1 - ζ ^ 2 = 0
    · -- at `ζ = 1` and `ζ = -1` the extension is given by the regular solution
      have hR1 : (R : ℝ) = 1 := by
        rw [← hζ, ← pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero, ← norm_pow,
          ← sub_eq_zero.1 h1, norm_one]
      rw [hR1]
      exact exists_analyticAt_of_eqOn_mul_factorRegular hc
    · exact hfa.differentiableOn.exists_analyticAt_of_spheroidal_factor_equation isOpen_ball
        (convex_ball 0 _) (mem_ball_self (by exact_mod_cast hf.r_pos))
        (eventually_factorSeries_ode m lam c2 j) h1
  · intro hf
    exact ⟨_, (AnalyticOnNhd.eqOn_mul_factorRegular (fun z _ ↦ hf.analyticAt z)
      (convex_ball 1 2).isPreconnected (mem_ball_self two_pos) subset_rfl
      (.of_forall (factorSeries_ode_of_differentiable hf))).mono ball_zero_one_subset⟩

end TauCeti
