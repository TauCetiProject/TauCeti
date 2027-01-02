/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Curvature
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Derivatives along the boundary of a `C²` domain

Functions that agree locally on the boundary have the same derivatives in tangent directions.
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

/-- Functions that agree locally along the frontier have equal derivatives on vectors
orthogonal to the outer normal. -/
theorem hasFDerivWithinAt_apply_eq_of_eventuallyEq (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hv : ⟪Ω.outerUnitNormal x, v⟫ = 0) {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {f g : WithLp 2 (ℝ × E) → F} {f' g' : WithLp 2 (ℝ × E) →L[ℝ] F}
    (hf : HasFDerivWithinAt f f' (frontier Ω) x) (hg : HasFDerivWithinAt g g' (frontier Ω) x)
    (he : f =ᶠ[𝓝[frontier Ω] x] g) : f' v = g' v := by
  obtain ⟨c, h₀, hd, hcF⟩ := hΩ.exists_hasDerivAt_eventually_mem_frontier hx hv
  apply hf.unique_on (hg.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx))
  exact h₀ ▸ hd.mem_tangentConeAt hcF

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
    have he := hΩ.hasFDerivWithinAt_apply_eq_of_eventuallyEq hx hw hu.hasFDerivAt.hasFDerivWithinAt
      (hasFDerivWithinAt_const a _ _) hD
    simpa only [IsZeroApply.zero_apply, ← inner_gradient_left, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left,
      sub_eq_zero, mul_comm] using he
  · simp [gradient_eq_zero_of_not_differentiableAt hu]

/-- Under locally constant Dirichlet data the tangential Hessian is the second fundamental form
multiplied by the outer normal derivative. -/
theorem inner_hessianOperator_eq_of_eventuallyEq (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : DifferentiableAt ℝ (∇ u) x) (hD : ∀ᶠ y in 𝓝[frontier Ω] x, u y = a)
    {w : WithLp 2 (ℝ × E)} (hv : ⟪Ω.outerUnitNormal x, v⟫ = 0)
    (hw : ⟪Ω.outerUnitNormal x, w⟫ = 0) :
    ⟪w, hessianOperator u x v⟫ =
      ⟪∇ u x, Ω.outerUnitNormal x⟫ * ⟪w, fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x v⟫ := by
  have hg := hu.hasFDerivAt.hasFDerivWithinAt (s := frontier Ω)
  rw [fderiv_gradient] at hg
  have hn := (hΩ.differentiableOn_outerUnitNormal x hx).hasFDerivWithinAt
  have h := hΩ.hasFDerivWithinAt_apply_eq_of_eventuallyEq hx hv hg ((hg.inner ℝ hn).smul hn) (by
    filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr hD] with y hy hyD
    exact hΩ.gradient_eq_smul_outerUnitNormal_of_eventuallyEq hy hyD)
  rw [h]
  simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_right, real_inner_smul_right, inner_eq_zero_symm.mp hw, mul_zero, add_zero]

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
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hi := mem_orthogonal_singleton_iff_inner_right.mp (b i).property
  exact hΩ.inner_hessianOperator_eq_of_eventuallyEq hx hu hD hi hi

end Set.IsC2Domain
