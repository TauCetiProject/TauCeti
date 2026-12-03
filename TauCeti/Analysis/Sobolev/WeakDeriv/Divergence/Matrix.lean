/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The divergence of a `C¹` matrix field

Let `E` be a finite-dimensional real inner product space and `G : E → E →L[ℝ] F` a `C¹` field of
linear maps, a matrix field when `F = E`. Its divergence in the second index is the field

`(div G)(x) = ∑ᵢ ∂ᵢG(x) eᵢ`, that is `(div G)ⱼ = ∂ₖGⱼₖ`,

for an orthonormal basis `eᵢ` of `E`; it does not depend on the basis. This is the convention of
the incompressible Navier–Stokes equations, where `(u · ∇) v = div (v ⊗ u)` for a divergence-free
field `u`. This file proves the two forms of the identity `div G = ∑ᵢ ∂ᵢG eᵢ` against weakly
differentiable fields that the weak theory of matrix fields uses.

* `ContDiffOn.hasWeakDivergenceOn_adjoint_apply`: for every vector `a`, the field `x ↦ G(x)† a`, the
  row of `G` in the direction `a`, has weak divergence `⟪a, div G⟫`. This is the form of the
  divergence of a matrix field in, for instance,
  `TauCeti.coeFn_lerayProjection_heatSemigroup_eq_oseenKernel_convolution`.
* `ContDiff.memLp_sum_fderiv_apply_of_hasCompactSupport`: the divergence `∑ᵢ ∂ᵢG eᵢ` of a `C¹`
  compactly supported field lies in every `Lᵖ`.
* `TauCeti.HasWeakFDerivOn.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv`:
  integration by parts, `∫ ⟪G, Dψ⟫_HS = -∫ ⟪div G, ψ⟫` when `G` also has compact support and `ψ`
  has weak derivative `Dψ`, with matrices paired by the Hilbert–Schmidt inner product. So `div G`
  represents the functional `ψ ↦ -∫ ⟪G, Dψ⟫_HS`, which is how a matrix field enters the weak
  formulation of the Stokes system.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace

/-- **The divergence of a `C¹` compactly supported field lies in every `Lᵖ`.** For a `C¹` field
`G : E → E →L[ℝ] F` with compact support and vectors `vᵢ`, the field `x ↦ ∑ᵢ DG(x) vᵢ vᵢ` lies in
`Lᵖ(μ)` for every `p` and every measure `μ` that is finite on compact sets. -/
theorem _root_.ContDiff.memLp_sum_fderiv_apply_of_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → E →L[ℝ] F} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) {ι : Type*} [Fintype ι] (v : ι → E) {p : ℝ≥0∞} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] :
    MemLp (fun x ↦ ∑ i, fderiv ℝ G x (v i) (v i)) p μ :=
  (continuous_finsetSum _ fun i _ ↦ ((hG.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((hGc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] E →L[ℝ] F ↦ ∑ i, A (v i) (v i)) (by simp))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {ι : Type*} [Fintype ι]

/-- **The rows of a `C¹` matrix field have weak divergence `⟪a, div G⟫`.** For a field
`G : E → E →L[ℝ] E` that is `C¹` on an open set `Ω`, an orthonormal basis `eᵢ` and a vector `a`,
the field `x ↦ G(x)† a` has weak divergence `x ↦ ⟪a, ∑ᵢ ∂ᵢG(x) eᵢ⟫` on `Ω`, for an additive Haar
measure. -/
theorem _root_.ContDiffOn.hasWeakDivergenceOn_adjoint_apply [μ.IsAddHaarMeasure]
    {G : E → E →L[ℝ] E} {Ω : Opens E} (hG : ContDiffOn ℝ 1 G Ω) (b : OrthonormalBasis ι ℝ E)
    (a : E) :
    HasWeakDivergenceOn μ Ω (fun x ↦ adjoint (G x) a)
      fun x ↦ ⟪a, ∑ i, fderiv ℝ G x (b i) (b i)⟫_ℝ := by
  set L : (E →L[ℝ] E) →L[ℝ] E := (apply ℝ E a).comp (starL' ℝ).toContinuousLinearMap
  have hL : (fun x ↦ adjoint (G x) a) = fun x ↦ L (G x) :=
    funext fun x ↦ by simp [L, star_eq_adjoint]
  rw [hL]
  refine (L.contDiff.comp_contDiffOn hG).hasWeakDivergenceOn.congr_ae (.rfl)
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (.of_forall fun x hx ↦ ?_))
  have hd : HasFDerivAt (L ∘ G) (L.comp (fderiv ℝ G x)) x :=
    L.hasFDerivAt.comp x (((hG.differentiableOn one_ne_zero) x hx).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt
  dsimp only
  rw [hd.fderiv, LinearMap.trace_eq_sum_inner _ b, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [L, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe, starL'_apply,
    apply_apply, star_eq_adjoint, adjoint_inner_right, coe_coe]
  exact real_inner_comm _ _

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Integration by parts against a `C¹` matrix field.** Let `G : E → E →L[ℝ] F` be `C¹` with
compact support in an open set `Ω`, and let `ψ : E → F` have weak derivative `Dψ` on `Ω`. Then,
for every orthonormal basis `eᵢ` of `E`,

`∫ ⟪G, Dψ⟫_HS = -∫ ⟪∑ᵢ ∂ᵢG eᵢ, ψ⟫`,

where `⟪·, ·⟫_HS` is the Hilbert–Schmidt inner product: the divergence of `G` in its second index
represents the functional `ψ ↦ -∫ ⟪G, Dψ⟫_HS`. -/
theorem HasWeakFDerivOn.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv
    {Ω : Opens E} {ψ : E → F} {D : E → E →L[ℝ] F} (hψ : HasWeakFDerivOn μ Ω ψ D)
    {G : E → E →L[ℝ] F} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (hGΩ : tsupport G ⊆ Ω) (b : OrthonormalBasis ι ℝ E) :
    ∫ x, (G x).hilbertSchmidtInner (D x) ∂μ =
      -∫ x, ⟪∑ i, fderiv ℝ G x (b i) (b i), ψ x⟫_ℝ ∂μ := by
  set H := hilbertSchmidtInnerSL (W := E) (V := F)
  have hH (A B : E →L[ℝ] F) : H A B = A.hilbertSchmidtInner B := by
    simp [H]
  have hΦ : ContDiff ℝ 1 fun x ↦ H (G x) := by
    -- `H.contDiff` does not unify with the instances on the operator space, so expand `H`.
    have hHG : (fun x ↦ H (G x)) = fun x ↦ ∑ j, (innerSL ℝ (G x (b j))).comp (apply ℝ F (b j)) :=
      funext fun x ↦ ext fun B ↦ by simp [hH, hilbertSchmidtInner_eq_sum _ _ b]
    rw [hHG]
    exact ContDiff.sum fun j _ ↦
      ((innerSL ℝ (E := F)).contDiff.comp (hG.clm_apply contDiff_const)).clm_comp contDiff_const
  have key := hψ.integral_clm_apply_eq_neg_sum_fderiv b.toBasis hΦ (hGc.comp_left H.map_zero)
    ((tsupport_comp_subset H.map_zero G).trans hGΩ)
  -- Each term of the sum is `∫ ⟪∂ᵢG eᵢ, ψ⟫`.
  have hterm (i : ι) (x : E) :
      fderiv ℝ (fun x ↦ H (G x)) x (b.toBasis i)
          ((LinearMap.toContinuousLinearMap (b.toBasis.coord i)).smulRight (ψ x)) =
        ⟪fderiv ℝ G x (b i) (b i), ψ x⟫_ℝ := by
    have hd : HasFDerivAt (fun x ↦ H (G x)) (H.comp (fderiv ℝ G x)) x :=
      H.hasFDerivAt.comp x ((hG.differentiable one_ne_zero) x).hasFDerivAt
    rw [hd.fderiv]
    classical
    simp [hH, hilbertSchmidtInner_eq_sum _ _ b, b.inner_eq_ite, apply_ite, eq_comm (a := i)]
  have hint (i : ι) : Integrable (fun x ↦ ⟪fderiv ℝ G x (b i) (b i), ψ x⟫_ℝ) μ := by
    have hc : Continuous fun x ↦ innerSL ℝ (fderiv ℝ G x (b i) (b i)) :=
      (innerSL ℝ).continuous.comp
        (((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)
    set g : (E →L[ℝ] E →L[ℝ] F) → F →L[ℝ] ℝ := fun A ↦ innerSL ℝ (A (b i) (b i))
    have hg : g 0 = 0 := by simp [g]
    exact hψ.locallyIntegrableOn.integrable_clm_apply_of_hasCompactSupport (A := g ∘ fderiv ℝ G)
      hc.continuousOn ((hGc.fderiv ℝ).comp_left hg)
      ((tsupport_comp_subset hg _).trans ((tsupport_fderiv_subset ℝ).trans hGΩ))
  simp only [hH, hterm] at key
  simp_rw [key, sum_inner]
  rw [integral_finsetSum _ fun i _ ↦ hint i]

end TauCeti
