/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
public import TauCeti.Analysis.InnerProductSpace.OuterUnitNormal
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Coordinates
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic

/-!
# The outer unit normal of a Lipschitz domain

Let `Ω` be a Lipschitz domain in a finite-dimensional real inner product space `F` of dimension
`n`, with surface measure `Hⁿ⁻¹ = μHE[n - 1]` on its frontier. A Lipschitz boundary may have
corners and edges, where there is no normal, but these form a null set: at `Hⁿ⁻¹`-almost every
frontier point `Ω` has exactly one outer unit normal in the pointwise sense of
`Set.IsOuterUnitNormalAt`, namely `Set.outerUnitNormal Ω x`
(`Set.IsLipschitzDomain.ae_isOuterUnitNormalAt_iff`). At almost every frontier point it is also the
measure-theoretic outer normal `TauCeti.outerNormal`, defined through the distributional derivative
of the indicator of `Ω` (`Set.IsLipschitzDomain.ae_outerUnitNormal_eq_outerNormal`). So the
divergence theorem holds with the pointwise normal,

`∫_Ω div φ = ∫_{∂Ω} ⟪φ, ν⟫ dHⁿ⁻¹`, `ν = Set.outerUnitNormal Ω`.

No dimension is excluded; for `n = 1` the frontier is a discrete set of points and `H⁰` counts
them. Boundedness of `Ω` is only used for fields without compact support.

## The argument

In a boundary chart `Ω` is the region above the graph of a Lipschitz function `γ`. By Rademacher's
theorem `γ` is differentiable at almost every tangential parameter, and the graph parametrization
carries null sets of parameters to `Hⁿ⁻¹`-null sets. Since `F` is second countable, almost every
frontier point therefore has a chart whose graph is differentiable there
(`Set.IsLipschitzDomain.ae_exists_isLipschitzChartWith_differentiableAt`). At such a point both the
pointwise normal (`TauCeti.isOuterUnitNormalAt_iff_of_symm_mem_iff`) and, on the reduced boundary,
the measure-theoretic one (`TauCeti.outerNormal_eq_of_hasGradientAt`) are given by the classical
formula `e⁻¹ ((-1, ∇γ) / √(1 + ‖∇γ‖²))`.

## Main results

* `Set.IsLipschitzDomain.ae_exists_isLipschitzChartWith_differentiableAt`: Rademacher's theorem on
  a Lipschitz boundary.
* `Set.IsLipschitzDomain.ae_isOuterUnitNormalAt_iff`,
  `Set.IsLipschitzDomain.ae_isOuterUnitNormalAt`: existence and uniqueness of the
  outer unit normal almost everywhere on the frontier.
* `Set.IsLipschitzDomain.ae_outerUnitNormal_eq_outerNormal`: agreement with the measure-theoretic
  outer normal.
* `Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerUnitNormal` and
  its variant with suffix `_of_isBounded`:
  the divergence theorem with the pointwise normal, for compactly supported `C¹` fields and, on a
  bounded domain, for fields that are `C¹` near its closure.

## References

* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, Theorem 2.7.1.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.1 (Rademacher's theorem) and §5.8.
-/

public section

open MeasureTheory Module Set TauCeti Topology TopologicalSpace
open scoped NNReal RealInnerProductSpace Gradient

namespace Set.IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Set F}

/-- **Rademacher's theorem on a Lipschitz boundary.** For surface measure, almost every frontier
point `x` of a Lipschitz domain lies in a boundary chart whose graph function `γ` is differentiable
at the tangential coordinate of `x`. -/
theorem ae_exists_isLipschitzChartWith_differentiableAt (hΩ : Ω.IsLipschitzDomain E) :
    ∀ᵐ x ∂μHE[finrank ℝ F - 1].restrict (frontier Ω),
      ∃ (K : ℝ≥0) (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (a b : ℝ),
        Ω.IsLipschitzChartWith K e γ a b ∧ e x ∈ normalCylinder a b ∧
          DifferentiableAt ℝ γ (e x).snd := by
  rw [ae_restrict_iff' isClosed_frontier.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  obtain ⟨hxΩ, -⟩ := Classical.not_imp.1 hx
  obtain ⟨L, hL⟩ := isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.1 hΩ x hxΩ
  obtain ⟨e, φ, a, b, hex, hc⟩ := (Ω.isLipschitzDomainAtWith_iff L x).1 hL
  -- Give `E` the inner product, finite dimension and Borel structure of its image in `F`.
  let A := e.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry A.symmInr
  have _ : FiniteDimensional ℝ E := A.finiteDimensional_snd
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hd := hc.ae_restrict_frontier_inter_iff.2 (ae_restrict_of_ae
    (hc.lipschitzWith.ae_differentiableAt (μ := volume)))
  rw [ae_restrict_iff' (measurableSet_frontier_inter_preimage_normalCylinder Ω e a b), ae_iff,
    e.linearIsometryEquiv.finrank_snd] at hd
  have hC : e ⁻¹' normalCylinder a b ∈ 𝓝 x := by
    refine ((isOpen_normalCylinder a b).preimage e.continuous).mem_nhds ?_
    rw [mem_preimage, hex]
    exact zero_mem_normalCylinder hc.toIsLipschitzChart.height_pos hc.toIsLipschitzChart.radius_pos
  refine ⟨_, inter_mem_nhdsWithin _ hC, measure_mono_null ?_ hd⟩
  rintro y ⟨hy, hyC⟩
  obtain ⟨hyΩ, hy⟩ := Classical.not_imp.1 hy
  exact Classical.not_imp.2 ⟨⟨hyΩ, hyC⟩, fun hyd ↦
    hy ⟨L, e, φ, a, b, hc, hyC, hyd⟩⟩

/-- **The outer unit normal of a Lipschitz domain exists and is unique almost everywhere.** At
almost every frontier point `x`, for surface measure, `Set.outerUnitNormal Ω x` is an outer unit
normal of `Ω`, and the only one (Sauter–Schwab, Theorem 2.7.1). -/
theorem ae_isOuterUnitNormalAt_iff (hΩ : Ω.IsLipschitzDomain E) :
    ∀ᵐ x ∂μHE[finrank ℝ F - 1].restrict (frontier Ω),
      ∀ n, Ω.IsOuterUnitNormalAt x n ↔ n = Ω.outerUnitNormal x := by
  filter_upwards [hΩ.ae_exists_isLipschitzChartWith_differentiableAt,
    ae_restrict_mem isClosed_frontier.measurableSet] with x ⟨K, e, γ, a, b, hc, hxC, hd⟩ hx n
  let A := e.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry A.symmInr
  have _ : FiniteDimensional ℝ E := A.finiteDimensional_snd
  have h := fun n ↦ isOuterUnitNormalAt_iff_of_symm_mem_iff (n := n) hc.lipschitzWith.continuous
    (fun z hz ↦ hc.symm_mem_iff hz) hxC hx hd
  rw [outerUnitNormal_eq_of_iff h, h]

/-- **The outer unit normal of a Lipschitz domain exists almost everywhere** on the frontier, for
surface measure. For uniqueness see `Set.IsLipschitzDomain.ae_isOuterUnitNormalAt_iff`. -/
theorem ae_isOuterUnitNormalAt (hΩ : Ω.IsLipschitzDomain E) :
    ∀ᵐ x ∂μHE[finrank ℝ F - 1].restrict (frontier Ω),
      Ω.IsOuterUnitNormalAt x (Ω.outerUnitNormal x) :=
  hΩ.ae_isOuterUnitNormalAt_iff.mono fun _ hx ↦ (hx _).2 rfl

/-- `Set.outerUnitNormal Ω` is a unit vector at almost every frontier point of a Lipschitz
domain. -/
theorem ae_norm_outerUnitNormal (hΩ : Ω.IsLipschitzDomain E) :
    ∀ᵐ x ∂μHE[finrank ℝ F - 1].restrict (frontier Ω), ‖Ω.outerUnitNormal x‖ = 1 :=
  hΩ.ae_isOuterUnitNormalAt.mono fun _ hx ↦ hx.norm_eq_one

/-- **The pointwise and the measure-theoretic outer normal of a Lipschitz domain agree.** For every
additive Haar measure `μ` and open set `U`, at almost every frontier point in `U`, for surface
measure, `Set.outerUnitNormal Ω` is the outer normal `TauCeti.outerNormal μ U Ω` of `Ω` in `U`. -/
theorem ae_outerUnitNormal_eq_outerNormal (hΩ : Ω.IsLipschitzDomain E) (μ : Measure F)
    [μ.IsAddHaarMeasure] (U : Opens F) :
    ∀ᵐ x ∂μHE[finrank ℝ F - 1].restrict (frontier Ω ∩ U),
      Ω.outerUnitNormal x = outerNormal μ U Ω x := by
  have hred := (hΩ.euclideanSpace.frontier_inter_ae_eq_reducedBoundary (μ := μ) U).mem_iff
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
      hΩ.ae_exists_isLipschitzChartWith_differentiableAt,
    ae_restrict_mem (isClosed_frontier.measurableSet.inter U.isOpen.measurableSet),
    ae_restrict_of_ae hred] with x ⟨K, e, γ, a, b, hc, hxC, hd⟩ hx hxr
  let A := e.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry A.symmInr
  have _ : FiniteDimensional ℝ E := A.finiteDimensional_snd
  rw [outerUnitNormal_eq_of_symm_mem_iff hc.lipschitzWith.continuous
      (fun z hz ↦ hc.symm_mem_iff hz) hxC hx.1 hd,
    outerNormal_eq_of_hasGradientAt (hxr.1 hx) hd.hasGradientAt]
  filter_upwards [((isOpen_normalCylinder a b).preimage e.continuous).mem_nhds hxC] with z hz
  exact hc.mem_iff hz

/-- The outer unit normal of a Lipschitz domain is almost everywhere strongly measurable for the
surface measure on its frontier. -/
theorem aestronglyMeasurable_outerUnitNormal (hΩ : Ω.IsLipschitzDomain E) :
    AEStronglyMeasurable Ω.outerUnitNormal (μHE[finrank ℝ F - 1].restrict (frontier Ω)) := by
  have h := hΩ.ae_outerUnitNormal_eq_outerNormal volume ⊤
  rw [Opens.coe_top, inter_univ] at h
  exact measurable_outerNormal.aestronglyMeasurable.congr (h.mono fun _ hx ↦ hx.symm)

/-- **The divergence theorem on a Lipschitz domain, with the pointwise outer unit normal.** For
every `C¹` vector field `φ` with compact support,

`∫_Ω div φ = ∫_{∂Ω} ⟪φ, ν⟫ dHⁿ⁻¹`,

where `div φ = tr (Dφ)` and `ν = Set.outerUnitNormal Ω`. The domain need not be bounded. -/
theorem setIntegral_trace_fderiv_eq_setIntegral_inner_outerUnitNormal
    (hΩ : Ω.IsLipschitzDomain E) {φ : F → F} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ x in frontier Ω, ⟪φ x, Ω.outerUnitNormal x⟫ ∂μHE[finrank ℝ F - 1] := by
  have h := hΩ.ae_outerUnitNormal_eq_outerNormal volume ⊤
  have hdiv := hΩ.euclideanSpace.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal ⊤ hφ hφc
    (subset_univ _)
  rw [Opens.coe_top, inter_univ] at h hdiv
  rw [hdiv]
  exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- **The divergence theorem on a bounded Lipschitz domain, with the pointwise outer unit normal.**
For every vector field `φ` that is `C¹` at each point of `closure Ω`,

`∫_Ω div φ = ∫_{∂Ω} ⟪φ, ν⟫ dHⁿ⁻¹`,

where `div φ = tr (Dφ)` and `ν = Set.outerUnitNormal Ω`. -/
theorem setIntegral_trace_fderiv_eq_setIntegral_inner_outerUnitNormal_of_isBounded
    (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded Ω) {φ : F → F}
    (hφ : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 φ x) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ x in frontier Ω, ⟪φ x, Ω.outerUnitNormal x⟫ ∂μHE[finrank ℝ F - 1] := by
  have h := hΩ.ae_outerUnitNormal_eq_outerNormal volume ⊤
  rw [Opens.coe_top, inter_univ] at h
  rw [hΩ.euclideanSpace.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded
    hb hφ]
  exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

end Set.IsLipschitzDomain
