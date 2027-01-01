/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.C2Domain
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.TangentialDerivative

/-!
# Tangential derivatives on the boundary of a `C²` domain

Let `Ω` be a domain of class `C²` with bounded frontier, outer unit normal `ν`
(`Set.outerUnitNormal`) and surface measure `TauCeti.boundaryMeasure`. For two vectors `v` and `w`
the operator

`M f = ⟪v, ν⟫ ∂_w f - ⟪w, ν⟫ ∂_v f`

is a tangential derivative along the frontier; for vectors `eⱼ`, `eₖ` of an orthonormal basis it is
`νⱼ ∂ₖ - νₖ ∂ⱼ`. This file proves that `M f` has integral zero over the frontier for `f` of class
`C¹` near it, and the resulting formula of integration by parts. Both are the statements over the
reduced boundary of `TauCeti.Analysis.BoundedVariation.ReducedBoundary.TangentialDerivative`: the
reduced boundary is the whole frontier up to a set of surface measure zero, and the
measure-theoretic outer normal is the pointwise one.

## Main results

* `Set.IsC2Domain.integral_smul_fderiv_sub_smul_fderiv_eq_zero`: the tangential derivative `M f` has
  integral zero over the bounded frontier of a `C²` domain.
* `Set.IsC2Domain.integral_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg`: integration by parts,
  `∫ B(f, M g) = -∫ B(M f, g)` for a continuous bilinear map `B`.

## References

* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, Wiley, 1983, Chapter 2.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Chapter 7.
-/

public section

open MeasureTheory Module Set TopologicalSpace TauCeti
open scoped RealInnerProductSpace

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Tangential derivatives integrate to zero on a `C²` domain.** Let `Ω` be a `C²` domain with
bounded frontier and outer unit normal `ν`. If `f` is of class `C¹` near every frontier point, then
for all vectors `v`, `w` the integral of `⟪v, ν⟫ ∂_w f - ⟪w, ν⟫ ∂_v f` over the boundary, against
the surface measure, vanishes. -/
theorem integral_smul_fderiv_sub_smul_fderiv_eq_zero (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded (frontier Ω)) {f : WithLp 2 (ℝ × E) → G}
    (hf : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 f x) (v w : WithLp 2 (ℝ × E)) :
    ∫ x, (⟪v, Ω.outerUnitNormal x⟫ • fderiv ℝ f x w -
      ⟪w, Ω.outerUnitNormal x⟫ • fderiv ℝ f x v) ∂boundaryMeasure Ω = 0 := by
  have hS := closure_minimal (reducedBoundary_subset_frontier (μ := volume) (Ω := ⊤) (s := Ω))
    isClosed_frontier
  have hb' := hb.subset (reducedBoundary_subset_frontier (μ := volume) (Ω := ⊤))
  rw [boundaryMeasure_def, (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.setIntegral_frontier_eq_setIntegral_reducedBoundary (μ := volume)]
  simpa only [hΩ.outerNormal_eq_outerUnitNormal (Opens.mem_top _)] using
    hb'.setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero
      (fun x hx ↦ hf x (hS hx)) v w

/-- **Integration by parts for tangential derivatives on a `C²` domain.** Let `Ω` be a `C²` domain
with bounded frontier and outer unit normal `ν`, and let `M h = ⟪v, ν⟫ ∂_w h - ⟪w, ν⟫ ∂_v h` for
fixed vectors `v` and `w`. If `f` and `g` are of class `C¹` near every frontier point, then for
every continuous bilinear map `B`, the integral of `B(f, M g)` over the boundary, against the
surface measure, is minus that of `B(M f, g)`. -/
theorem integral_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded (frontier Ω))
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G) {f : WithLp 2 (ℝ × E) → G₁} {g : WithLp 2 (ℝ × E) → G₂}
    (hf : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 g x)
    (v w : WithLp 2 (ℝ × E)) :
    ∫ x, B (f x) (⟪v, Ω.outerUnitNormal x⟫ • fderiv ℝ g x w -
        ⟪w, Ω.outerUnitNormal x⟫ • fderiv ℝ g x v) ∂boundaryMeasure Ω =
      -∫ x, B (⟪v, Ω.outerUnitNormal x⟫ • fderiv ℝ f x w -
        ⟪w, Ω.outerUnitNormal x⟫ • fderiv ℝ f x v) (g x) ∂boundaryMeasure Ω := by
  have hS := closure_minimal (reducedBoundary_subset_frontier (μ := volume) (Ω := ⊤) (s := Ω))
    isClosed_frontier
  have hb' := hb.subset (reducedBoundary_subset_frontier (μ := volume) (Ω := ⊤))
  simp only [boundaryMeasure_def, (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.setIntegral_frontier_eq_setIntegral_reducedBoundary (μ := volume)]
  simpa only [hΩ.outerNormal_eq_outerUnitNormal (Opens.mem_top _)] using
    hb'.setIntegral_reducedBoundary_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg B
      (fun x hx ↦ hf x (hS hx)) (fun x hx ↦ hg x (hS hx)) v w

end Set.IsC2Domain
