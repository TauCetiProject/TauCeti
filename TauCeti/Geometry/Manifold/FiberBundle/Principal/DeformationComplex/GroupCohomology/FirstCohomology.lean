/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.CentralCurvature
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# De Rham and group cohomology in degree one

For the comparison with group cohomology we assume finite-dimensional boundaryless base and
group models.

Let `A` be a flat connection form on a smooth principal `G`-bundle `P → B` over a connected
σ-compact Hausdorff base without boundary, with Lie algebra `𝔤`, and let `ρ : π₁(B, b₀) →* G` be the
holonomy representation based at a point `x₀` of the total space over `b₀`. The first cohomology of
the deformation complex `Ω⁰(ad P) → Ω¹(ad P) → Ω²(ad P)` of `A`
(`TauCeti.PrincipalBundle.adCohomologyOne`) is the first group cohomology of the fundamental group
with values in `𝔤_(Ad ρ)`:

`H¹_A(B; ad P) ≃ H¹(π₁(B, b₀); 𝔤_(Ad ρ))`

(`TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivH1`). The class of a form `b` with
`d_A b = 0` is sent to the class of its period cocycle
(`TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle`), which is a coboundary exactly when
`b = d_A ξ` for a section `ξ` of `ad P`. The isomorphism is compatible with the isomorphism of the
framed deformation space `T_fr` with `Z¹(π₁(B, b₀); 𝔤_(Ad ρ))` and with the projections
`T_fr → H¹_A` and `Z¹ → H¹`
(`TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivH1_toCohomologyOne`).

For a connection whose curvature is only central, `H¹_A(B; ad P)` is isomorphic to the first group
cohomology with values in the adjoint holonomy representation of `A`
(`TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivAdHolonomyH1`), compatibly with the
isomorphism of `T_fr` with the group cocycles
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivAdHolonomyCocycles₁`) and
with the projections, because both are the quotient of the framed deformation space by the image of
the coboundary of `𝔤`.

For the isomorphisms, the base and the model space of `𝔤` live in `Type`, because
`groupCohomology.H1` takes the group and the coefficients in the universe of the coefficient ring
`ℝ`. The finite-dimensionality results need only the base in `Type`.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivH1`: the isomorphism.
* `TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivAdHolonomyH1`: the isomorphism for a
  connection with central curvature.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivH1_toCohomologyOne`: compatibility
  with the framed deformation space.
* `TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivAdHolonomyH1_toCohomologyOne`: the
  same compatibility for a connection with central curvature.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.finiteDimensional_of_fg`,
  `TauCeti.PrincipalBundle.adCohomologyOne.finiteDimensional_of_fg`: for a connection with
  central curvature, both spaces are finite-dimensional when the fundamental group of the base is
  finitely generated, for instance over a closed surface.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the identification of the group cohomology with the de Rham cohomology of the flat
  adjoint bundle).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B : Type} {G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  [T2Space B] [PathConnectedSpace B] [SigmaCompactSpace B]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hA : IsConnectionForm A)
  (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

/-- **De Rham and group cohomology agree in degree one.** For a flat connection `A` over a connected
σ-compact Hausdorff base, with holonomy representation `ρ` based at `x₀`, the period cocycle induces
an isomorphism `H¹_A(B; ad P) ≃ H¹(π₁(B, b₀); 𝔤_(Ad ρ))`. -/
def adCohomologyOneEquivH1 :
    adCohomologyOne hβ hA ≃ₗ[ℝ] groupCohomology.H1 (adHolonomyRep hp x₀ hx₀) :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker ((groupCohomology.H1π (adHolonomyRep hp x₀ hx₀)).hom ∘ₗ
      periodCocycle hβ hA hp x₀ hx₀)) (by
    ext b
    refine Iff.trans ?_ ((coe_periodCocycle_mem_coboundaries₁_iff hβ hA hp x₀ hx₀ b).symm.trans
      (groupCohomology.H1π_eq_zero_iff _).symm)
    rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range])).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((groupCohomology.H1π_surjective (adHolonomyRep hp x₀ hx₀)).comp
        (periodCocycle_surjective hβ hA hp x₀ hx₀)))

/-- The class of a form `b` is sent to the class of its period cocycle. -/
@[simp]
theorem adCohomologyOneEquivH1_mk (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    adCohomologyOneEquivH1 hβ hA hp x₀ hx₀ (adCohomologyOne.mk hβ hA b) =
      groupCohomology.H1π (adHolonomyRep hp x₀ hx₀) (periodCocycle hβ hA hp x₀ hx₀ b) := by
  rw [adCohomologyOneEquivH1, LinearEquiv.trans_apply, adCohomologyOne.mk_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply]

/-- **The two comparison isomorphisms are compatible**: the projection `T_fr → H¹_A(B; ad P)`
corresponds to the projection `Z¹(π₁(B, b₀); 𝔤_(Ad ρ)) → H¹(π₁(B, b₀); 𝔤_(Ad ρ))`. -/
@[simp]
theorem adCohomologyOneEquivH1_toCohomologyOne (c : adFramedDeformationSpace hβ hA x₀) :
    adCohomologyOneEquivH1 hβ hA hp x₀ hx₀
        (adFramedDeformationSpace.toCohomologyOne hβ hA x₀ c) =
      groupCohomology.H1π (adHolonomyRep hp x₀ hx₀)
        (adFramedDeformationSpaceEquivCocycles₁ hβ hA hp x₀ hx₀ c) := by
  obtain ⟨b, rfl⟩ := adFramedDeformationSpace.mk_surjective hβ hA x₀ c
  rw [adFramedDeformationSpace.toCohomologyOne_mk, adCohomologyOneEquivH1_mk,
    adFramedDeformationSpaceEquivCocycles₁_mk]

/-! ### Connections with central curvature -/

section CentralCurvature

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]

-- The base point is declared again, so that it comes after the curvature hypothesis as in
-- `adFramedDeformationSpaceEquivAdHolonomyCocycles₁`.
variable (hF' : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

/-- The kernel of `T_fr → H¹_A(B; ad P)` corresponds to that of `Z¹ → H¹`: both are the image of the
coboundary of `𝔤`. -/
private theorem ker_toCohomologyOne_eq_ker_H1π :
    LinearMap.ker (adFramedDeformationSpace.toCohomologyOne hβ hA x₀) = LinearMap.ker
      ((groupCohomology.H1π (Rep.of (adHolonomyRepresentation hβ hA hF' x₀ hx₀))).hom ∘ₗ
        (adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF' x₀ hx₀).toLinearMap) := by
  ext x
  rw [← adFramedDeformationSpace.range_coboundary hβ hA x₀ hF', LinearMap.mem_ker]
  refine Iff.trans ?_ (groupCohomology.H1π_eq_zero_iff
    (adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF' x₀ hx₀ x)).symm
  refine exists_congr fun v ↦ ?_
  rw [← coe_adFramedDeformationSpaceEquivAdHolonomyCocycles₁_coboundary, DFunLike.coe_fn_eq,
    (adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF' x₀ hx₀).injective.eq_iff]

/-- **De Rham and group cohomology agree in degree one for central curvature.** Let `A` be a
connection whose curvature is central, every bracket `[F_A(v, w), z]` being zero, over a connected
σ-compact Hausdorff base, and let `σ` be its adjoint holonomy representation
(`TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation`). The isomorphism
`T_fr ≃ Z¹(π₁(B, b₀); 𝔤_σ)` induces an isomorphism `H¹_A(B; ad P) ≃ H¹(π₁(B, b₀); 𝔤_σ)`. -/
def adCohomologyOneEquivAdHolonomyH1 :
    adCohomologyOne hβ hA ≃ₗ[ℝ]
      groupCohomology.H1 (Rep.of (adHolonomyRepresentation hβ hA hF' x₀ hx₀)) :=
  ((LinearMap.quotKerEquivOfSurjective _
    (adFramedDeformationSpace.toCohomologyOne_surjective hβ hA x₀)).symm.trans
      (Submodule.quotEquivOfEq _ _ (ker_toCohomologyOne_eq_ker_H1π hβ hA hF' x₀ hx₀))).trans
    (LinearMap.quotKerEquivOfSurjective _ ((groupCohomology.H1π_surjective _).comp
      (adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF' x₀ hx₀).surjective))

/-- **The two comparison isomorphisms are compatible for central curvature**: the projection
`T_fr → H¹_A(B; ad P)` corresponds to the projection `Z¹(π₁(B, b₀); 𝔤_σ) → H¹(π₁(B, b₀); 𝔤_σ)`. -/
@[simp]
theorem adCohomologyOneEquivAdHolonomyH1_toCohomologyOne
    (x : adFramedDeformationSpace hβ hA x₀) :
    adCohomologyOneEquivAdHolonomyH1 hβ hA hF' x₀ hx₀
        (adFramedDeformationSpace.toCohomologyOne hβ hA x₀ x) =
      groupCohomology.H1π (Rep.of (adHolonomyRepresentation hβ hA hF' x₀ hx₀))
        (adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF' x₀ hx₀ x) := by
  let e := LinearMap.quotKerEquivOfSurjective _
    (adFramedDeformationSpace.toCohomologyOne_surjective hβ hA x₀)
  have he : e.symm (adFramedDeformationSpace.toCohomologyOne hβ hA x₀ x) =
      Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq e).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x).symm
  rw [adCohomologyOneEquivAdHolonomyH1, LinearEquiv.trans_apply, LinearEquiv.trans_apply, he,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- The class of a form `b` is sent to the class of the cocycle of its class in the framed
deformation space. -/
@[simp]
theorem adCohomologyOneEquivAdHolonomyH1_mk (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    adCohomologyOneEquivAdHolonomyH1 hβ hA hF' x₀ hx₀ (adCohomologyOne.mk hβ hA b) =
      groupCohomology.H1π (Rep.of (adHolonomyRepresentation hβ hA hF' x₀ hx₀))
        (adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF' x₀ hx₀
          (adFramedDeformationSpace.mk hβ hA x₀ b)) := by
  rw [← adFramedDeformationSpace.toCohomologyOne_mk hβ hA x₀ b,
    adCohomologyOneEquivAdHolonomyH1_toCohomologyOne]

end CentralCurvature

end TauCeti.PrincipalBundle.IsConnectionForm

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B : Type} {G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  [T2Space B] [PathConnectedSpace B] [SigmaCompactSpace B]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hA : IsConnectionForm A) (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) {b₀ : B}

include hF

namespace adFramedDeformationSpace

/-- **The framed deformation space is finite-dimensional over a base with finitely generated
fundamental group**, for instance over a closed surface: the framed deformation space of a
connection with central curvature, in particular of a flat connection, is then
finite-dimensional. -/
theorem finiteDimensional_of_fg [Group.FG (FundamentalGroup B b₀)] (x₀ : ManifoldTotalSpace G P)
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) :
    FiniteDimensional ℝ (adFramedDeformationSpace hβ hA x₀) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra IG G) := inferInstanceAs (FiniteDimensional ℝ EG)
  exact Module.Finite.equiv
    (IsConnectionForm.adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF x₀ hx₀).symm

end adFramedDeformationSpace

namespace adCohomologyOne

/-- **The first cohomology is finite-dimensional over a base with finitely generated fundamental
group**, for instance over a closed surface: `H¹_A(B; ad P)` is then finite-dimensional for a
connection `A` with central curvature, in particular for a flat one. -/
theorem finiteDimensional_of_fg (b₀ : B) [Group.FG (FundamentalGroup B b₀)] :
    FiniteDimensional ℝ (adCohomologyOne hβ hA) := by
  obtain ⟨x₀, hx₀⟩ := ManifoldTotalSpace.proj_surjective G P b₀
  have := adFramedDeformationSpace.finiteDimensional_of_fg hβ hA hF x₀ hx₀
  exact Module.Finite.of_surjective _ (adFramedDeformationSpace.toCohomologyOne_surjective hβ hA x₀)

end adCohomologyOne

end TauCeti.PrincipalBundle
