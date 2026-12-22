/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem

/-!
# Uniqueness of weak solutions tested against test functions

Let `a` be measurable and uniformly elliptic on an open set `Ω ⊆ ℝⁿ` of finite measure, and let
`c` be measurable, bounded and nonnegative. Two functions `u, u' ∈ H¹(Ω)` with `u - u' ∈ H¹₀(Ω)`
whose energy forms for `-∂ᵢ(aⁱʲ ∂ⱼ·) + c ·` agree on every test function are equal
(`TauCeti.PDE.UniformlyEllipticOn.eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`). In
particular two weak solutions of the Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = F` in `Ω`, `u = g` on
`∂Ω`, tested only against `C_c^∞(Ω)`, coincide, for any right-hand side `F` that acts on test
functions: no integrability of the data is needed. The difference `u - u'` solves the homogeneous
problem, which extends from test functions to all of `H¹₀(Ω)` by density
(`TauCeti.PDE.forall_energyFormH1_eq_zero_of_forall_testFunction`), and then vanishes by
Lax–Milgram
(`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`).

## References

D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Chapter 8, Theorem 8.3.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped Distributions ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam gamma : ℝ}

/-- **Uniqueness of weak solutions of the Dirichlet problem.** On an open set `Ω` of finite
measure, let `a` be measurable and uniformly elliptic, and let `c` be measurable with
`0 ≤ c ≤ γ` on `Ω`. If `u, u' ∈ H¹(Ω)` have the same boundary values, `u - u' ∈ H¹₀(Ω)`, and
`a(u, ψ) = a(u', ψ)` for every test function `ψ`, where `a(·, ·)` is the energy form of
`-∂ᵢ(aⁱʲ ∂ⱼ·) + c ·`, then `u = u'`. -/
theorem UniformlyEllipticOn.eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    {u u' : W1p mu Omega 2} (hsub : u - u' ∈ w1p0Submodule mu Omega 2)
    (htest : ∀ ψ : 𝓓(Omega, ℝ), energyFormH1 a 0 c u (W1p.ofTestFunctionₗ mu Omega 2 ψ) =
      energyFormH1 a 0 c u' (W1p.ofTestFunctionₗ mu Omega 2 ψ)) :
    u = u' := by
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (beta := 0) h.upper_nonneg ha
    aestronglyMeasurable_const hc (fun _ hx η ξ => h.upper_bound hx η ξ) (fun _ _ => by simp)
    hc_bound
  -- `u - u' ∈ H¹₀(Ω)` solves the homogeneous problem, so it vanishes by Lax–Milgram.
  have hzero := forall_energyFormH1_eq_zero_of_forall_testFunction hcoeff (u := u - u')
    fun ψ => by rw [energyFormH1_sub_left hcoeff, htest, sub_self]
  have huu' : (⟨_, hsub⟩ : W1p0 mu Omega 2) = 0 :=
    (h.existsUnique_forall_energyFormH1_eq_of_measure_ne_top ha hc hc_bound hc_nonneg hOmega
      0).unique (fun w => (hzero w).trans (by simp)) fun w => by simp
  exact sub_eq_zero.1 (congrArg Subtype.val huu')

end PDE

end TauCeti
