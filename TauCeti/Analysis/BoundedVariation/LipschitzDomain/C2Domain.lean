/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.ContDiff
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The divergence theorem on a bounded `C²` domain

A `C²` domain `Ω ⊆ ℝ × E` (`Set.IsC2Domain`) has two outer normals: the pointwise outer unit normal
`Set.outerUnitNormal Ω`, characterized by the tangent half-space at each boundary point, and the
measure-theoretic outer normal `TauCeti.outerNormal`, the density of the derivative of the
indicator function of `Ω` with respect to its total variation. They agree at every boundary point,
since both are the classical unit normal of the graph of a boundary chart. The divergence theorem
for bounded Lipschitz domains, whose boundary term contains the measure-theoretic normal,
therefore becomes, on a bounded `C²` domain,

`∫_Ω div φ = ∫_{∂Ω} ⟪φ, ν⟫ dσ`,

with `ν` the outer unit normal and `σ` the surface measure `TauCeti.boundaryMeasure Ω`.

The dimension of `E` is assumed positive, so that the ambient dimension is at least two, as in the
theorems on Lipschitz domains used here.

## Main results

* `Set.IsC2Domain.outerNormal_eq_outerUnitNormal`: the two outer normals agree.
* `Set.IsC2Domain.setIntegral_trace_fderiv_eq_integral_inner_outerUnitNormal`: the divergence
  theorem on a bounded `C²` domain.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, §6.1 (integral theorems on
  bounded domains of class `C²`).
-/

public section

open Filter MeasureTheory Module Set TopologicalSpace TauCeti
open scoped RealInnerProductSpace Topology

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The ambient space `ℝ × E` of a `C²` domain has dimension at least two. -/
private theorem two_le_finrank : 2 ≤ finrank ℝ (WithLp 2 (ℝ × E)) := by
  have : 0 < finrank ℝ E := finrank_pos
  simp only [WithLp.finrank_prod, finrank_self]
  omega

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- Off the frontier of a set the measure-theoretic outer normal is `0`, since the perimeter
measure vanishes near the point. -/
private theorem outerNormal_eq_zero_of_notMem_frontier {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure F} [μ.IsAddHaarMeasure] {U : Opens F} {s : Set F} {x : F}
    (hx : x ∉ frontier s) : outerNormal μ U s x = 0 := by
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (isClosed_frontier.isOpen_compl.mem_nhds hx)
  rw [← neg_zero]
  refine outerNormal_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT hr] with ρ hρ
  rw [Measure.restrict_eq_zero.2 (measure_mono_null (preimage_mono
    ((Metric.closedBall_subset_closedBall hρ.2).trans hrs))
      variationMeasure_indicator_compl_frontier_eq_zero), average_zero_measure]

/-- **The two outer normals of a `C²` domain agree**: at every point `x` of the open set `U`, the
measure-theoretic outer normal of `Ω` in `U` is the pointwise outer unit normal. Off the boundary
both are `0`. -/
theorem outerNormal_eq_outerUnitNormal {μ : Measure (WithLp 2 (ℝ × E))} [μ.IsAddHaarMeasure]
    (hΩ : Ω.IsC2Domain) {U : Opens (WithLp 2 (ℝ × E))} {x : WithLp 2 (ℝ × E)} (hxU : x ∈ U) :
    outerNormal μ U Ω x = Ω.outerUnitNormal x := by
  by_cases hx : x ∈ frontier Ω
  swap
  · rw [outerNormal_eq_zero_of_notMem_frontier hx, outerUnitNormal_eq_zero_of_notMem_frontier hx]
  obtain ⟨e, φ, a, b, hex, ha, hb, -, hφ, -, hgraph⟩ := (isC2Domain_iff.1 hΩ).2 x hx
  have hL := (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
  have hxC : e x ∈ normalCylinder a b := hex ▸ zero_mem_normalCylinder ha hb
  have hC : ∀ᶠ z in nhds x, e z ∈ normalCylinder a b :=
    e.continuous.continuousAt.preimage_mem_nhds ((isOpen_normalCylinder a b).mem_nhds hxC)
  have hs : ∀ᶠ z in nhds x, z ∈ Ω ↔ φ (e z).snd < (e z).fst :=
    hC.mono fun z hz ↦ by simpa using hgraph _ hz
  rw [outerUnitNormal_eq_of_symm_mem_iff hφ.continuous hgraph hxC hx
    (hφ.differentiable two_ne_zero _)]
  exact (mem_reducedBoundary_and_outerNormal_eq_of_contDiffAt two_le_finrank
    (locallyIntegrableOn_indicator_const hΩ.isOpen.measurableSet.nullMeasurableSet 1)
    (fun _ hK _ ↦ hL.exists_opens_totalVariationOn_indicator_ne_top hK) hxU hx
    (hφ.of_le (by norm_num)).contDiffAt hs).2

/-- **The divergence theorem on a bounded `C²` domain.** For a vector field `φ` of class `C¹` near
every point of the closure of `Ω`, the integral of its divergence over `Ω` is the integral of its
component along the outer unit normal over the boundary, against the surface measure. -/
theorem setIntegral_trace_fderiv_eq_integral_inner_outerUnitNormal (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) {φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hφ : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 φ x) :
    ∫ x in Ω, LinearMap.trace ℝ _ (fderiv ℝ φ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ x, ⟪φ x, Ω.outerUnitNormal x⟫ ∂boundaryMeasure Ω := by
  rw [(hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded two_le_finrank hb hφ,
    boundaryMeasure_def]
  simp only [hΩ.outerNormal_eq_outerUnitNormal (Opens.mem_top _)]

end Set.IsC2Domain
