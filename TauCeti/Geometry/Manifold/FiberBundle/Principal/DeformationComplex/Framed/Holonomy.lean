/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Framed

/-!
# The dimension of the framed deformation space of a flat connection

Let `A` be a flat connection form on a smooth principal `G`-bundle `P → B` over a connected
finite-dimensional base without boundary, with Lie algebra `𝔤`, and fix a point `x₀` of the total
space over `b`. Its framed deformation space
`T_fr = ker (d_A : Ω¹ → Ω²) / d_A {ξ ∈ Ω⁰ | ξ(x₀) = 0}`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace`) is the first-order deformation space of the
framed moduli of flat connections at `A`, and it sits in the short exact sequence
`0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A → 0`, where `ev(H⁰_A)` is the space of values at `x₀` of the
parallel sections of the adjoint bundle
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_map_eq`). This file
identifies `ev(H⁰_A)` in the dimension count of this sequence.

* **The dimension in terms of `H⁰_A`.** Over a connected base a parallel section is determined by
  its value at `x₀` (`TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_injective`),
  so `ev(H⁰_A)` is a copy of `H⁰_A` and
  `dim T_fr + dim H⁰_A = dim H¹_A + dim 𝔤`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq`),
  that is, `dim T_fr = dim H¹_A + dim 𝔤 - dim H⁰_A`.
* **The dimension in terms of the holonomy representation.** The values at `x₀` of the parallel
  sections are the invariants `𝔤^(Ad ρ)` of the adjoint action of the holonomy representation
  `ρ : π₁(B, b) →* G` based at `x₀`
  (`TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv_eq_invariants`), so
  `dim T_fr + dim 𝔤^(Ad ρ) = dim H¹_A + dim 𝔤`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_invariants_eq`). Here
  `𝔤 / 𝔤^(Ad ρ)` is the space of group coboundaries `B¹(π₁(B, b); 𝔤_(Ad ρ))`, the image of
  `v ↦ (γ ↦ Ad(ρ(γ)) v - v)`, so this is the dimension count of the framed tangent
  `0 → 𝔤 / H⁰ → Z¹ → H¹ → 0` on the de Rham side.

## Main results

* `TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq`:
  `dim T_fr + dim H⁰_A = dim H¹_A + dim 𝔤`.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_invariants_eq`:
  `dim T_fr + dim 𝔤^(Ad ρ) = dim H¹_A + dim 𝔤`.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), 737–756, §2 (the based gauge group and the framed moduli space).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the deformation complex of a flat
  connection).
-/

public section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle.adFramedDeformationSpace

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  [T2Space B] [PreconnectedSpace B] [T2Space G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
  (x₀ : ManifoldTotalSpace G P) (hF : gaugeCurvature β A = 0)

include hF in
/-- **The dimension of the framed deformation space of a flat connection**, over a connected
base: `dim T_fr + dim H⁰_A = dim H¹_A + dim 𝔤`, where `H⁰_A` is the space of parallel sections of
the adjoint bundle. So `dim T_fr = dim H¹_A + dim 𝔤 - dim H⁰_A`. -/
theorem finrank_add_finrank_ker_adCovariantDeriv_eq
    [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    Module.finrank ℝ (adFramedDeformationSpace hβ hA x₀) +
        Module.finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) =
      Module.finrank ℝ (adCohomologyOne hβ hA) + Module.finrank ℝ EG := by
  -- The values at `x₀` of the parallel sections are the range of the injective evaluation.
  have hmap : (LinearMap.ker (adCovariantDeriv hβ hA)).map (evalAdTensorialForms IB IG x₀) =
      LinearMap.range
        (evalAdTensorialForms IB IG x₀ ∘ₗ (LinearMap.ker (adCovariantDeriv hβ hA)).subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hinj : Injective
      (evalAdTensorialForms IB IG x₀ ∘ₗ (LinearMap.ker (adCovariantDeriv hβ hA)).subtype) :=
    fun ξ η h ↦ hA.evalKerAdCovariantDeriv_injective hβ x₀ <| by
      rwa [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        Submodule.subtype_apply, hA.evalAdTensorialForms_coe_eq_evalKerAdCovariantDeriv hβ x₀,
        hA.evalAdTensorialForms_coe_eq_evalKerAdCovariantDeriv hβ x₀] at h
  have h := finrank_add_finrank_map_eq hβ hA x₀ hF
  rwa [hmap, LinearMap.finrank_range_of_inj hinj] at h

include hF in
/-- **The dimension of the framed deformation space through the holonomy representation**, over a
connected base: `dim T_fr + dim 𝔤^(Ad ρ) = dim H¹_A + dim 𝔤`, where `𝔤^(Ad ρ)` is the space of
invariants of the adjoint action of the holonomy representation `ρ` of `π₁(B, b)` based at `x₀`. -/
theorem finrank_add_finrank_invariants_eq [CompleteSpace EG] [BoundarylessManifold IG G]
    [FiniteDimensional ℝ (adCohomologyOne hβ hA)]
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Module.finrank ℝ (adFramedDeformationSpace hβ hA x₀) +
        Module.finrank ℝ (Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
          (WithHorizontalLeafTopology.holonomy hp x₀ hx₀))) =
      Module.finrank ℝ (adCohomologyOne hβ hA) + Module.finrank ℝ EG := by
  rw [← hA.finrank_ker_adCovariantDeriv_eq_finrank_invariants hβ hF hp x₀ hx₀]
  exact finrank_add_finrank_ker_adCovariantDeriv_eq hβ hA x₀ hF

end TauCeti.PrincipalBundle.adFramedDeformationSpace
