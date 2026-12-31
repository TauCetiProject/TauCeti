/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Curvature
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Derivatives along a Dirichlet boundary

Where a function is locally constant on the boundary of a `C²` domain, its gradient is normal.
If the gradient is differentiable, the second fundamental form determines the tangential
Hessian and hence the tangential contribution to the Laplacian.

See P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Chapter 3.
-/

public section

open Filter Topology TauCeti Laplacian Submodule
open scoped RealInnerProductSpace Gradient

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set (WithLp 2 (ℝ × E))} {u : WithLp 2 (ℝ × E) → ℝ} {x v : WithLp 2 (ℝ × E)} {a : ℝ}

section Tangent

variable [CompleteSpace E]

/-- A function locally constant along the boundary has normal gradient at that point. -/
theorem gradient_eq_smul_outerUnitNormal_of_eventuallyEq (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hD : ∀ᶠ y in 𝓝[frontier Ω] x, u y = a) :
    ∇ u x = ⟪∇ u x, Ω.outerUnitNormal x⟫ • Ω.outerUnitNormal x := by
  by_cases hu : DifferentiableAt ℝ u x
  · apply ext_inner_right ℝ
    intro v
    have hw : ⟪Ω.outerUnitNormal x, v - ⟪Ω.outerUnitNormal x, v⟫ • Ω.outerUnitNormal x⟫ = 0 := by
      rw [inner_eq_zero_symm]
      simpa [hΩ.norm_outerUnitNormal hx] using
        inner_sub_div_norm_sq_smul_self_eq_zero (𝕜 := ℝ) v (Ω.outerUnitNormal x)
    obtain ⟨c, h₀, hd, hcF⟩ := hΩ.exists_hasDerivAt_eventually_mem_frontier hx hw
    subst x
    have hc := tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt, hcF⟩
    have he := (hu.hasFDerivAt.comp_hasDerivAt 0 hd).unique
      ((hasDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq (hc.eventually hD))
    rw [← inner_gradient_left, inner_sub_right, real_inner_smul_right, sub_eq_zero, mul_comm] at he
    rw [real_inner_smul_left]
    exact he
  · simp [gradient_eq_zero_of_not_differentiableAt hu]

/-- Under locally constant Dirichlet data the tangential Hessian is the second fundamental form
multiplied by the outer normal derivative. -/
theorem inner_hessianOperator_eq_of_eventuallyEq (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : DifferentiableAt ℝ (∇ u) x) (hD : ∀ᶠ y in 𝓝[frontier Ω] x, u y = a)
    (hv : ⟪Ω.outerUnitNormal x, v⟫ = 0) :
    ⟪v, hessianOperator u x v⟫ =
      ⟪∇ u x, Ω.outerUnitNormal x⟫ * ⟪v, fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x v⟫ := by
  obtain ⟨c, h₀, hd, hcF⟩ := hΩ.exists_hasDerivAt_eventually_mem_frontier hx hv
  subst x
  have hc := tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt, hcF⟩
  have hg := hu.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [fderiv_gradient] at hg
  have hn := (hΩ.differentiableOn_outerUnitNormal _ hx).hasFDerivWithinAt.comp_hasDerivAt 0 hd hcF
  have h := hg.unique (((hg.inner ℝ hn).smul hn).congr_of_eventuallyEq (by
    filter_upwards [hcF, hc.eventually (eventually_eventually_nhdsWithin.mpr hD)] with t ht hDt
    exact hΩ.gradient_eq_smul_outerUnitNormal_of_eventuallyEq ht hDt))
  rw [h]
  simp only [inner_add_right, real_inner_smul_right,
    Function.comp_apply, inner_eq_zero_symm.mp hv, mul_zero, add_zero]

end Tangent

variable [FiniteDimensional ℝ E]

/-- Splitting the Laplacian into its tangential and normal traces at a Dirichlet boundary. -/
theorem laplacian_eq_of_eventuallyEq (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : DifferentiableAt ℝ (∇ u) x) (hD : ∀ᶠ y in 𝓝[frontier Ω] x, u y = a) :
    Δ u x = ⟪∇ u x, Ω.outerUnitNormal x⟫ * Ω.sumPrincipalCurvatures x +
      ⟪Ω.outerUnitNormal x, hessianOperator u x (Ω.outerUnitNormal x)⟫ := by
  let b := stdOrthonormalBasis ℝ (ℝ ∙ Ω.outerUnitNormal x)ᗮ
  rw [laplacian_eq_trace_fderiv_gradient, fderiv_gradient,
    LinearMap.trace_eq_trace_orthogonalProjectionOnto_comp_comp_subtype_add_inner _
      (hΩ.norm_outerUnitNormal hx),
    LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner _ _ b,
    sumPrincipalCurvatures_eq_sum_inner Ω x b, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ hΩ.inner_hessianOperator_eq_of_eventuallyEq
    hx hu hD (mem_orthogonal_singleton_iff_inner_right.mp (b i).property))

end Set.IsC2Domain
