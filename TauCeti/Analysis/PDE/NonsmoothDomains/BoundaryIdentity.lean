/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.C2Domain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Curvature
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Flux
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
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
conditions along boundary curves. For constant Dirichlet data the gradient is normal, so the
tangential trace of the Hessian involves the sum of the principal curvatures. For homogeneous
Neumann data the gradient is tangent, and the flux is the second fundamental form evaluated
on this vector.

Gauss–Green and smooth approximation yield the two integral identities for functions of
class `C²` near the closure. On convex domains the boundary terms are nonnegative, so the
`L²` norm of the Hessian is bounded by that of the Laplacian with constant one.

See P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Chapter 3.
-/

public section

open Filter Topology TauCeti MeasureTheory Laplacian Submodule
open scoped RealInnerProductSpace Gradient

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set (WithLp 2 (ℝ × E))} {u : WithLp 2 (ℝ × E) → ℝ} {x v : WithLp 2 (ℝ × E)} {a : ℝ}

section Tangent

variable [CompleteSpace E]

/-- A function constant on the boundary has normal gradient there. -/
theorem gradient_eq_smul_outerUnitNormal_of_eqOn (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hD : EqOn u (fun _ ↦ a) (frontier Ω)) :
    ∇ u x = ⟪∇ u x, Ω.outerUnitNormal x⟫ • Ω.outerUnitNormal x := by
  by_cases hu : DifferentiableAt ℝ u x
  · apply ext_inner_right ℝ
    intro v
    have hw : ⟪Ω.outerUnitNormal x, v - ⟪Ω.outerUnitNormal x, v⟫ • Ω.outerUnitNormal x⟫ = 0 := by
      rw [inner_eq_zero_symm]
      simpa [hΩ.norm_outerUnitNormal hx] using
        inner_sub_div_norm_sq_smul_self_eq_zero (𝕜 := ℝ) v (Ω.outerUnitNormal x)
    obtain ⟨c, h₀, hd, hcF⟩ := hΩ.exists_hasDerivAt_eventually_mem_frontier hx hw
    have he := (hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm).unique
      ((hasDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq (hcF.mono fun _ ht ↦ hD ht))
    rw [← inner_gradient_left, inner_sub_right, real_inner_smul_right, sub_eq_zero, mul_comm] at he
    rw [real_inner_smul_left]
    exact he
  · simp [gradient_eq_zero_of_not_differentiableAt hu]

/-- Under constant Dirichlet data the tangential Hessian is the second fundamental form
multiplied by the outer normal derivative. -/
theorem inner_hessianOperator_eq_of_eqOn (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : ContDiffAt ℝ 2 u x) (hD : EqOn u (fun _ ↦ a) (frontier Ω))
    (hv : ⟪Ω.outerUnitNormal x, v⟫ = 0) :
    ⟪v, hessianOperator u x v⟫ =
      ⟪∇ u x, Ω.outerUnitNormal x⟫ * ⟪v, fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x v⟫ := by
  obtain ⟨c, h₀, hd, hcF⟩ := hΩ.exists_hasDerivAt_eventually_mem_frontier hx hv
  subst x
  have hg := hu.hasDerivAt_gradient_comp hd
  have hn := (hΩ.differentiableOn_outerUnitNormal _ hx).hasFDerivWithinAt.comp_hasDerivAt 0 hd hcF
  have h := hg.unique (((hg.inner ℝ hn).smul hn).congr_of_eventuallyEq
    (hcF.mono fun _ ht ↦ hΩ.gradient_eq_smul_outerUnitNormal_of_eqOn ht hD))
  rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    Function.comp_apply, inner_eq_zero_symm.mp hv, mul_zero, add_zero]

end Tangent

variable [FiniteDimensional ℝ E]

/-- Splitting the Laplacian into its tangential and normal traces at a Dirichlet boundary. -/
theorem laplacian_eq_of_eqOn (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : ContDiffAt ℝ 2 u x) (hD : EqOn u (fun _ ↦ a) (frontier Ω)) :
    Δ u x = ⟪∇ u x, Ω.outerUnitNormal x⟫ * Ω.sumPrincipalCurvatures x +
      ⟪Ω.outerUnitNormal x, hessianOperator u x (Ω.outerUnitNormal x)⟫ := by
  let b := stdOrthonormalBasis ℝ (ℝ ∙ Ω.outerUnitNormal x)ᗮ
  rw [laplacian_eq_trace_fderiv_gradient, fderiv_gradient,
    LinearMap.trace_eq_trace_orthogonalProjectionOnto_comp_comp_subtype_add_inner _
      (hΩ.norm_outerUnitNormal hx),
    LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner _ _ b,
    sumPrincipalCurvatures_eq_sum_inner Ω x b, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ hΩ.inner_hessianOperator_eq_of_eqOn
    hx hu hD (mem_orthogonal_singleton_iff_inner_right.mp (b i).property))

/-- The Hessian flux through a Dirichlet boundary. -/
theorem inner_hessianFlux_outerUnitNormal_of_eqOn (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : ContDiffAt ℝ 2 u x) (hD : EqOn u (fun _ ↦ a) (frontier Ω)) :
    ⟪hessianFlux u x, Ω.outerUnitNormal x⟫ =
      Ω.sumPrincipalCurvatures x * ⟪∇ u x, Ω.outerUnitNormal x⟫ ^ 2 := by
  have he := congrArg (hessianOperator u x) (hΩ.gradient_eq_smul_outerUnitNormal_of_eqOn hx hD)
  rw [hessianFlux_apply, inner_sub_left, real_inner_smul_left, he, map_smul,
    real_inner_smul_left, real_inner_comm _ (hessianOperator u x _),
    hΩ.laplacian_eq_of_eqOn hx hu hD]
  ring

/-- The Hessian flux through a homogeneous Neumann boundary. Here the gradient itself is
tangent, so it can serve as the velocity of the differentiating curve. -/
theorem inner_hessianFlux_outerUnitNormal_of_neumann (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hu : ContDiffAt ℝ 2 u x) (hN : ∀ y ∈ frontier Ω, ⟪∇ u y, Ω.outerUnitNormal y⟫ = 0) :
    ⟪hessianFlux u x, Ω.outerUnitNormal x⟫ =
      ⟪∇ u x, fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x (∇ u x)⟫ := by
  obtain ⟨c, h₀, hd, hcF⟩ := hΩ.exists_hasDerivAt_eventually_mem_frontier hx
    (inner_eq_zero_symm.mp (hN x hx))
  subst x
  have hg := hu.hasDerivAt_gradient_comp hd
  have hn := (hΩ.differentiableOn_outerUnitNormal _ hx).hasFDerivWithinAt.comp_hasDerivAt 0 hd hcF
  have he := (hg.inner ℝ hn).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (hcF.mono fun _ ht ↦ hN _ ht))
  rw [hessianFlux_apply, inner_sub_left, real_inner_smul_left, hN _ hx, mul_zero, zero_sub]
  exact (eq_neg_of_add_eq_zero_left he).symm

variable [MeasurableSpace E] [BorelSpace E]

private theorem integral_hessianFlux_of_contDiffAt (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 3 u y) :
    (∫ y in Ω, Δ u y ^ 2 - (hessianOperator u y).hilbertSchmidtNorm ^ 2) =
      ∫ y, ⟪hessianFlux u y, Ω.outerUnitNormal y⟫ ∂boundaryMeasure Ω := by
  rw [← hΩ.setIntegral_trace_fderiv_eq_integral_inner_outerUnitNormal hb
    (φ := hessianFlux u) (fun y hy ↦ (hu y hy).contDiffAt_hessianFlux)]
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

/-- **Dirichlet boundary identity.** For constant boundary data, the excess of the Laplacian
energy is the integral of the squared normal derivative weighted by the sum of the principal
curvatures. -/
theorem setIntegral_laplacian_sq_sub_eq_of_eqOn (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 u y)
    (hD : EqOn u (fun _ ↦ a) (frontier Ω)) :
    (∫ y in Ω, Δ u y ^ 2) - (∫ y in Ω, (hessianOperator u y).hilbertSchmidtNorm ^ 2) =
      ∫ y, Ω.sumPrincipalCurvatures y * ⟪∇ u y, Ω.outerUnitNormal y⟫ ^ 2 ∂boundaryMeasure Ω := by
  rw [hΩ.setIntegral_laplacian_sq_sub_eq_integral_hessianFlux hb hu, boundaryMeasure_def]
  exact setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦
    hΩ.inner_hessianFlux_outerUnitNormal_of_eqOn hy (hu y (frontier_subset_closure hy)) hD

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
    hΩ.inner_hessianFlux_outerUnitNormal_of_neumann hy (hu y (frontier_subset_closure hy)) hN

/-- **Miranda–Talenti inequality** on a bounded convex `C²` domain with constant Dirichlet
data. -/
theorem setIntegral_sq_hilbertSchmidtNorm_hessianOperator_le_setIntegral_laplacian_sq_of_eqOn
    (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω)
    (hu : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 u y) (hD : EqOn u (fun _ ↦ a) (frontier Ω)) :
    (∫ y in Ω, (hessianOperator u y).hilbertSchmidtNorm ^ 2) ≤ ∫ y in Ω, Δ u y ^ 2 := by
  rw [← sub_nonneg, hΩ.setIntegral_laplacian_sq_sub_eq_of_eqOn hb hu hD, boundaryMeasure_def]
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
