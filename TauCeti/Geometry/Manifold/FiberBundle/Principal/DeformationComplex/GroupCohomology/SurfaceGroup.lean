/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Framed
public import TauCeti.GroupTheory.SurfaceGroup.Basic
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.CentralCurvature
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup

/-!
# The Euler formula for connections with central curvature over a surface

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`, whose
curvature is central: every bracket `[F_A(v, w), z]` vanishes. Flat connections are an example, and
so are the projectively flat connections on a unitary bundle of nonzero degree. Let `B` be
connected, σ-compact, Hausdorff and without boundary, and let its fundamental group be that of the
closed orientable surface of genus `g`, given by an isomorphism
`TauCeti.SurfaceGroup.Orientable g 0 ≃* π₁(B, b₀)`. This file computes the dimensions of the first
cohomology `H¹_A(B; ad P)` of the deformation complex of `A`
(`TauCeti.PrincipalBundle.adCohomologyOne`) and of its framed deformation space `T_fr`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace`), in terms of the space
`H⁰_A(B; ad P) = ker (d_A : Ω⁰ → Ω¹)` of parallel sections of the adjoint bundle:

`dim H¹_A = (2g - 2) dim 𝔤 + 2 dim H⁰_A`, `dim T_fr = (2g - 1) dim 𝔤 + dim H⁰_A`,

written without subtraction. The Lie algebra is assumed to carry a nondegenerate `Ad`-invariant
bilinear form, which makes the adjoint representation self-dual. For compact `G` such a form is
obtained by averaging.

The framed deformation space is isomorphic to the space of one-cocycles of `π₁(B, b₀)` with values
in the adjoint holonomy representation `σ` of `A`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_adFramedDeformationSpace_equiv_cocycles₁`),
which for a flat connection is `Ad ∘ ρ` for the holonomy representation `ρ`, and `H⁰_A` is
isomorphic to the space of invariants of `σ`. So the formula for `T_fr` is the count of cocycles of
a surface group (`Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm`), and
the formula for `H¹_A` follows from the exact sequence `0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A → 0`.

## Main results

* `adFramedDeformationSpace.finrank_add_finrank_of_orientable_of_isInvariantForm`,
  `adFramedDeformationSpace.finrank_add_finrank_of_orientable_of_compactSpace` (in the namespace
  `TauCeti.PrincipalBundle`): the dimension of the framed deformation space over a surface.
* `adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_isInvariantForm`,
  `adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_compactSpace` (in the namespace
  `TauCeti.PrincipalBundle`): the Euler formula over a surface.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the deformation complex and connections with
  central curvature).
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the dimension of the space of cocycles of a surface group).
-/

public section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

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
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  [T2Space B] [PathConnectedSpace B] [SigmaCompactSpace B]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hA : IsConnectionForm A) (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)
  {b₀ : B} {g : ℕ} (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)
  {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}

include hF

namespace adFramedDeformationSpace

include e

/-- **The dimension of the framed deformation space over a surface**, for an invariant form: if the
fundamental group of the base is that of the closed orientable surface of genus `g` and the Lie
algebra `𝔤` carries a nondegenerate `Ad`-invariant bilinear form, then
`dim T_fr + dim 𝔤 = 2g dim 𝔤 + dim H⁰_A(B; ad P)` for a connection `A` with central
curvature. -/
theorem finrank_add_finrank_of_orientable_of_isInvariantForm
    (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
    (hΦ' : Φ.Nondegenerate) (x₀ : ManifoldTotalSpace G P)
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) :
    finrank ℝ (adFramedDeformationSpace hβ hA x₀) + finrank ℝ EG =
      2 * g * finrank ℝ EG + finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra IG G) := inferInstanceAs (FiniteDimensional ℝ EG)
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  let σ := IsConnectionForm.centralHolonomyRepresentation hβ hA hF x₀ hx₀
  obtain ⟨Ψ, -⟩ :=
    IsConnectionForm.exists_adFramedDeformationSpace_equiv_cocycles₁ hβ hA hF x₀ hx₀
  have h := Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm
    (σ.comp (e : SurfaceGroup.Orientable g 0 →* FundamentalGroup B b₀))
    ((IsConnectionForm.isInvariantForm_centralHolonomyRepresentation hβ hA hF x₀ hx₀ hΦ).comp _) hΦ'
  rw [Representation.invariants_comp_of_surjective σ _ e.surjective,
    IsConnectionForm.invariants_centralHolonomyRepresentation,
    ← hA.finrank_ker_adCovariantDeriv_eq hβ x₀,
    ← (groupCohomology.cocycles₁CompEquiv σ e).finrank_eq, ← Ψ.finrank_eq] at h
  -- The Lie algebra is the tangent space at `1`, which is the model space `EG` by definition.
  have hdim : finrank ℝ (GroupLieAlgebra IG G) = finrank ℝ EG := rfl
  rwa [hdim] at h

/-- **The dimension of the framed deformation space over a surface**, for a compact structure
group: if the fundamental group of the base is that of the closed orientable surface of genus `g`,
then `dim T_fr + dim 𝔤 = 2g dim 𝔤 + dim H⁰_A(B; ad P)` for a connection `A` with central
curvature. -/
theorem finrank_add_finrank_of_orientable_of_compactSpace [CompactSpace G]
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) :
    finrank ℝ (adFramedDeformationSpace hβ hA x₀) + finrank ℝ EG =
      2 * g * finrank ℝ EG + finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  obtain ⟨Φ, hΦ, hsymm, -, hsep⟩ :=
    Lie.exists_bilinForm_isInvariantForm_adjointRepresentation (I := IG) (G := G)
  exact finrank_add_finrank_of_orientable_of_isInvariantForm hβ hA hF e hΦ
    (hsymm.isRefl.nondegenerate_iff_separatingLeft.2 hsep) x₀ hx₀

end adFramedDeformationSpace

namespace adCohomologyOne

include e

/-- **The Euler formula for a connection with central curvature over a surface**, for an invariant
form: if the fundamental group of the base is that of the closed orientable surface of genus `g` and
the Lie algebra `𝔤` carries a nondegenerate `Ad`-invariant bilinear form, then
`dim H¹_A(B; ad P) + 2 dim 𝔤 = 2g dim 𝔤 + 2 dim H⁰_A(B; ad P)`, that is,
`dim H¹_A = (2g - 2) dim 𝔤 + 2 dim H⁰_A`. -/
theorem finrank_add_two_mul_finrank_of_orientable_of_isInvariantForm
    (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
    (hΦ' : Φ.Nondegenerate) :
    finrank ℝ (adCohomologyOne hβ hA) + 2 * finrank ℝ EG =
      2 * g * finrank ℝ EG + 2 * finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  obtain ⟨x₀, hx₀⟩ := ManifoldTotalSpace.proj_surjective G P b₀
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : Group.FG (FundamentalGroup B b₀) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨Ψ, -⟩ :=
    IsConnectionForm.exists_adFramedDeformationSpace_equiv_cocycles₁ hβ hA hF x₀ hx₀
  have : FiniteDimensional ℝ (GroupLieAlgebra IG G) := inferInstanceAs (FiniteDimensional ℝ EG)
  have : FiniteDimensional ℝ (adFramedDeformationSpace hβ hA x₀) :=
    Module.Finite.equiv Ψ.symm
  have : FiniteDimensional ℝ (adCohomologyOne hβ hA) :=
    Module.Finite.of_surjective _ (adFramedDeformationSpace.toCohomologyOne_surjective hβ hA x₀)
  have h := adFramedDeformationSpace.finrank_add_finrank_of_orientable_of_isInvariantForm
    hβ hA hF e hΦ hΦ' x₀ hx₀
  have h' := adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq hβ hA x₀ hF
  omega

/-- **The Euler formula for a connection with central curvature over a surface**, for a compact
structure group: if the fundamental group of the base is that of the closed orientable surface of
genus `g`, then `dim H¹_A(B; ad P) + 2 dim 𝔤 = 2g dim 𝔤 + 2 dim H⁰_A(B; ad P)`, that is,
`dim H¹_A = (2g - 2) dim 𝔤 + 2 dim H⁰_A`. -/
theorem finrank_add_two_mul_finrank_of_orientable_of_compactSpace [CompactSpace G] :
    finrank ℝ (adCohomologyOne hβ hA) + 2 * finrank ℝ EG =
      2 * g * finrank ℝ EG + 2 * finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  obtain ⟨Φ, hΦ, hsymm, -, hsep⟩ :=
    Lie.exists_bilinForm_isInvariantForm_adjointRepresentation (I := IG) (G := G)
  exact finrank_add_two_mul_finrank_of_orientable_of_isInvariantForm hβ hA hF e hΦ
    (hsymm.isRefl.nondegenerate_iff_separatingLeft.2 hsep)

end adCohomologyOne

end TauCeti.PrincipalBundle
