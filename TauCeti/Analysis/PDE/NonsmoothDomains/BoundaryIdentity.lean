/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.C2Domain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.BoundaryDerivative
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Flux
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation.Hessian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Integral.Bochner.Convergence.Composition
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Dirichlet and Neumann boundary identities for the Hessian energy

We evaluate the normal component of `TauCeti.hessianFlux` by differentiating the boundary
conditions along boundary curves. For locally constant Dirichlet data the gradient is normal,
so the tangential trace of the Hessian involves the sum of the principal curvatures. For homogeneous
Neumann data the gradient is tangent, and the flux is the second fundamental form evaluated
on this vector.

On bounded `C²` domains, Gauss–Green and smooth approximation yield the two integral
identities for functions of class `C²` near the closure. If the domain is also convex, the
boundary terms are nonnegative, so the `L²` norm of the Hessian is bounded by that of the
Laplacian with constant one.

See P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Chapter 3.
-/

public section

open Filter Topology TauCeti MeasureTheory Laplacian
open scoped RealInnerProductSpace Gradient

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set (WithLp 2 (ℝ × E))} {u : WithLp 2 (ℝ × E) → ℝ} {x : WithLp 2 (ℝ × E)} {a : ℝ}

variable [FiniteDimensional ℝ E]

/-- For locally constant Dirichlet data, the outward Hessian flux equals the sum of the
principal curvatures times the squared normal derivative. -/
theorem inner_hessianFlux_outerUnitNormal_of_eventuallyEq (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : DifferentiableAt ℝ (∇ u) x) (hD : ∀ᶠ y in 𝓝[frontier Ω] x, u y = a) :
    ⟪hessianFlux u x, Ω.outerUnitNormal x⟫ =
      Ω.sumPrincipalCurvatures x * ⟪∇ u x, Ω.outerUnitNormal x⟫ ^ 2 := by
  have he := congrArg (hessianOperator u x)
    (hΩ.gradient_eq_smul_outerUnitNormal_of_eventuallyEq hx hD)
  rw [hessianFlux_apply, inner_sub_left, real_inner_smul_left, he, map_smul,
    real_inner_smul_left, real_inner_comm _ (hessianOperator u x _),
    hΩ.laplacian_eq_of_eventuallyEq hx hu hD]
  ring

/-- For homogeneous Neumann data, the outward Hessian flux equals the second fundamental
form evaluated on the gradient. -/
theorem inner_hessianFlux_outerUnitNormal_of_neumann (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : DifferentiableAt ℝ (∇ u) x)
    (hN : ∀ᶠ y in 𝓝[frontier Ω] x, ⟪∇ u y, Ω.outerUnitNormal y⟫ = 0) :
    ⟪hessianFlux u x, Ω.outerUnitNormal x⟫ =
      ⟪∇ u x, fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x (∇ u x)⟫ := by
  have hxN := hN.self_of_nhdsWithin hx
  have hg := hu.hasFDerivAt.hasFDerivWithinAt (s := frontier Ω)
  rw [fderiv_gradient] at hg
  have hn := (hΩ.differentiableOn_outerUnitNormal x hx).hasFDerivWithinAt
  have he := hΩ.hasFDerivWithinAt_apply_eq_of_eventuallyEq hx (inner_eq_zero_symm.mp hxN)
    (hg.inner ℝ hn) (hasFDerivWithinAt_const 0 _ _) hN
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, IsZeroApply.zero_apply] at he
  rw [hessianFlux_apply, inner_sub_left, real_inner_smul_left, hxN, mul_zero, zero_sub]
  exact (eq_neg_of_add_eq_zero_left he).symm

variable [MeasurableSpace E] [BorelSpace E]

private theorem integral_hessianFlux_of_contDiffAt (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 3 u y) :
    (∫ y in Ω, Δ u y ^ 2 - (hessianOperator u y).hilbertSchmidtNorm ^ 2) =
      ∫ y, ⟪hessianFlux u y, Ω.outerUnitNormal y⟫ ∂boundaryMeasure Ω := by
  rw [← hΩ.setIntegral_trace_fderiv_eq_integral_inner_outerUnitNormal hb
    (φ := hessianFlux u) (fun y hy ↦ (hu y hy).contDiffAt_hessianFlux (by norm_num))]
  exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun y hy ↦
    (hu y (subset_closure hy)).trace_fderiv_hessianFlux.symm

/-- **Boundary identity without boundary conditions.** The excess of the Laplacian energy
over the Hessian energy is the total outward Hessian flux. Approximation before imposing
boundary data allows us to assume just `C²` regularity near the closure. -/
theorem setIntegral_laplacian_sq_sub_eq_integral_hessianFlux (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 u y) :
    (∫ y in Ω, Δ u y ^ 2) - (∫ y in Ω, (hessianOperator u y).hilbertSchmidtNorm ^ 2) =
      ∫ y, ⟪hessianFlux u y, Ω.outerUnitNormal y⟫ ∂boundaryMeasure Ω := by
  have hK := hb.isCompact_closure
  have hF := hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hF
  have hΔ : ContinuousOn (Δ u) (closure Ω) :=
    fun y hy ↦ (hu y hy).continuousAt_laplacian.continuousWithinAt
  have hH : ContinuousOn (hessianOperator u) (closure Ω) := fun y hy ↦
    ((hu y hy).contDiffAt_hessianOperator (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hHS := ContinuousLinearMap.continuous_hilbertSchmidtNorm.comp_continuousOn hH
  refine (integral_sub (μ := volume.restrict Ω)
    (((hΔ.pow 2).integrableOn_compact hK).mono_set subset_closure)
    (((hHS.pow 2).integrableOn_compact hK).mono_set subset_closure)).symm.trans ?_
  obtain ⟨g, hg, hlim⟩ := hK.exists_contDiff_tendstoUniformlyOn_gradient_hessianOperator hu
  have hc (n : ℕ) : Continuous (fun y ↦ (∇ (g n) y, hessianOperator (g n) y)) :=
    ((hg n).gradient_right (m := 0) (by simp)).continuous.prodMk
      ((hg n).contDiff_hessianOperator (m := 0) (by simp)).continuous
  have hv := hK.tendsto_integral_comp_of_tendstoUniformlyOn (μ := volume.restrict Ω)
    hK.measurableSet (by rw [Measure.restrict_restrict hK.measurableSet,
      inter_eq_right.mpr subset_closure])
    (Eventually.of_forall fun n ↦ (hc n).continuousOn) hlim
    (P := fun z ↦ traceCLM ℝ _ z.2 ^ 2 - z.2.hilbertSchmidtNorm ^ 2)
    ((((traceCLM ℝ _).continuous.comp continuous_snd).pow 2).sub
      ((ContinuousLinearMap.continuous_hilbertSchmidtNorm.comp continuous_snd).pow 2))
  have hs := hF.tendsto_integral_comp_of_tendstoUniformlyOn (μ := boundaryMeasure Ω)
    hF.measurableSet
    (by rw [boundaryMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_self])
    (Eventually.of_forall fun n ↦ (hc n).continuousOn.prodMk hΩ.continuousOn_outerUnitNormal)
    ((hlim.mono frontier_subset_closure).prodMk_same
      (tendstoUniformlyOn_const Ω.outerUnitNormal atTop (frontier Ω)))
    (P := fun z ↦ ⟪traceCLM ℝ _ z.1.2 • z.1.1 - z.1.2 z.1.1, z.2⟫) (by fun_prop)
  have htrace (f : WithLp 2 (ℝ × E) → ℝ) (y : WithLp 2 (ℝ × E)) :
      traceCLM ℝ _ (hessianOperator f y) = Δ f y := by
    rw [traceCLM_apply, ← fderiv_gradient, ← laplacian_eq_trace_fderiv_gradient]
  simp only [htrace, ← hessianFlux_apply] at hv hs
  exact tendsto_nhds_unique (hv.congr' (Eventually.of_forall fun n ↦
    hΩ.integral_hessianFlux_of_contDiffAt hb (u := g n) fun _ _ ↦
      ((hg n).of_le (by simp)).contDiffAt)) hs

/-- **Dirichlet boundary identity.** For locally constant boundary data, the excess of the
Laplacian energy is the integral of the squared normal derivative weighted by the sum of the
principal curvatures. -/
theorem setIntegral_laplacian_sq_sub_eq_of_dirichlet (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 u y)
    (hD : ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝[frontier Ω] x, u y = u x) :
    (∫ y in Ω, Δ u y ^ 2) - (∫ y in Ω, (hessianOperator u y).hilbertSchmidtNorm ^ 2) =
      ∫ y, Ω.sumPrincipalCurvatures y * ⟪∇ u y, Ω.outerUnitNormal y⟫ ^ 2 ∂boundaryMeasure Ω := by
  rw [hΩ.setIntegral_laplacian_sq_sub_eq_integral_hessianFlux hb hu, boundaryMeasure_def]
  exact setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦
    hΩ.inner_hessianFlux_outerUnitNormal_of_eventuallyEq hy
      (hu y (frontier_subset_closure hy)).hasFDerivAt_gradient.differentiableAt
      (hD y hy)

/-- **Neumann boundary identity.** For vanishing normal derivative, the excess of the
Laplacian energy is the integral of the second fundamental form on the tangential gradient. -/
theorem setIntegral_laplacian_sq_sub_eq_of_neumann (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 u y)
    (hN : ∀ y ∈ frontier Ω, ⟪∇ u y, Ω.outerUnitNormal y⟫ = 0) :
    (∫ y in Ω, Δ u y ^ 2) - (∫ y in Ω, (hessianOperator u y).hilbertSchmidtNorm ^ 2) =
      ∫ y, ⟪∇ u y, fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) y (∇ u y)⟫
        ∂boundaryMeasure Ω := by
  rw [hΩ.setIntegral_laplacian_sq_sub_eq_integral_hessianFlux hb hu, boundaryMeasure_def]
  exact setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦
    hΩ.inner_hessianFlux_outerUnitNormal_of_neumann hy
      (hu y (frontier_subset_closure hy)).hasFDerivAt_gradient.differentiableAt
      (eventually_nhdsWithin_of_forall hN)

/-- **Miranda–Talenti inequality** on a bounded convex `C²` domain with locally constant
Dirichlet data. -/
theorem setIntegral_sq_hilbertSchmidtNorm_hessianOperator_le_setIntegral_laplacian_sq_of_dirichlet
    (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω)
    (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 u y)
    (hD : ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝[frontier Ω] x, u y = u x) :
    (∫ y in Ω, (hessianOperator u y).hilbertSchmidtNorm ^ 2) ≤ ∫ y in Ω, Δ u y ^ 2 := by
  rw [← sub_nonneg, hΩ.setIntegral_laplacian_sq_sub_eq_of_dirichlet hb hu hD, boundaryMeasure_def]
  exact setIntegral_nonneg isClosed_frontier.measurableSet fun _ hy ↦
    mul_nonneg (hΩ.sumPrincipalCurvatures_nonneg hc hy) (sq_nonneg _)

/-- The constant-one Hessian estimate on a bounded convex `C²` domain with homogeneous
Neumann data. -/
theorem setIntegral_sq_hilbertSchmidtNorm_hessianOperator_le_setIntegral_laplacian_sq_of_neumann
    (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω)
    (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 u y)
    (hN : ∀ y ∈ frontier Ω, ⟪∇ u y, Ω.outerUnitNormal y⟫ = 0) :
    (∫ y in Ω, (hessianOperator u y).hilbertSchmidtNorm ^ 2) ≤ ∫ y in Ω, Δ u y ^ 2 := by
  rw [← sub_nonneg, hΩ.setIntegral_laplacian_sq_sub_eq_of_neumann hb hu hN, boundaryMeasure_def]
  exact setIntegral_nonneg isClosed_frontier.measurableSet fun y hy ↦
    hΩ.inner_fderivWithin_outerUnitNormal_nonneg hc hy (inner_eq_zero_symm.mp (hN y hy))

end Set.IsC2Domain
