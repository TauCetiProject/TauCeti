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
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Flat
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup

/-!
# The Euler formula for flat connections over a surface

Let `A` be a flat connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`,
over a connected σ-compact Hausdorff base without boundary whose fundamental group is that of the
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

The framed deformation space is the space of one-cocycles of `π₁(B, b₀)` with values in `𝔤_(Ad ρ)`,
where `ρ` is the holonomy representation
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁`), and `H⁰_A` is
the space of invariants of `𝔤_(Ad ρ)`. So the formula for `T_fr` is the count of cocycles of a
surface group
(`Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm`), and the
formula for `H¹_A` follows from the exact sequence `0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A → 0`.

## Main results

* `TauCeti.PrincipalBundle.adFramedDeformationSpace.finiteDimensional_of_fg`,
  `TauCeti.PrincipalBundle.adCohomologyOne.finiteDimensional_of_fg`: both spaces are
  finite-dimensional when the fundamental group of the base is finitely generated, in particular
  over a surface.
* `adFramedDeformationSpace.finrank_add_finrank_of_orientable_of_isInvariantForm`,
  `adFramedDeformationSpace.finrank_add_finrank_of_orientable_of_compactSpace` (in the namespace
  `TauCeti.PrincipalBundle`): the dimension of the framed deformation space over a surface.
* `adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_isInvariantForm`,
  `adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_compactSpace` (in the namespace
  `TauCeti.PrincipalBundle`): the Euler formula over a surface.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the deformation complex of a flat connection).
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
  (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
  {b₀ : B} {g : ℕ} (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)
  {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}

include hF

namespace adFramedDeformationSpace

/-- **The framed deformation space is finite-dimensional over a base with finitely generated
fundamental group**, for instance over a closed surface: the framed deformation space of a flat
connection is then finite-dimensional. -/
theorem finiteDimensional_of_fg [Group.FG (FundamentalGroup B b₀)] (x₀ : ManifoldTotalSpace G P)
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) :
    FiniteDimensional ℝ (adFramedDeformationSpace hβ hA x₀) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra IG G) := inferInstanceAs (FiniteDimensional ℝ EG)
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA hF
  exact Module.Finite.equiv (hA.adFramedDeformationSpaceEquivCocycles₁ hβ hF hp x₀ hx₀).symm

include e

/-- **The dimension of the framed deformation space over a surface**, for an invariant form: if the
fundamental group of the base is that of the closed orientable surface of genus `g` and the Lie
algebra `𝔤` carries a nondegenerate `Ad`-invariant bilinear form, then
`dim T_fr + dim 𝔤 = 2g dim 𝔤 + dim H⁰_A(B; ad P)` for a flat connection `A`. -/
theorem finrank_add_finrank_of_orientable_of_isInvariantForm
    (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
    (hΦ' : Φ.Nondegenerate) (x₀ : ManifoldTotalSpace G P)
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) :
    finrank ℝ (adFramedDeformationSpace hβ hA x₀) + finrank ℝ EG =
      2 * g * finrank ℝ EG + finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra IG G) := inferInstanceAs (FiniteDimensional ℝ EG)
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA hF
  let σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G) :=
    (Lie.adjointRepresentation ℝ IG G).comp (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)
  have h := Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm
    (σ.comp (e : SurfaceGroup.Orientable g 0 →* FundamentalGroup B b₀)) ((hΦ.comp _).comp _) hΦ'
  rw [Representation.invariants_comp_of_surjective σ _ e.surjective,
    ← hA.finrank_ker_adCovariantDeriv_eq_finrank_invariants hβ hF hp x₀ hx₀,
    ← (groupCohomology.cocycles₁CompEquiv σ e).finrank_eq,
    ← (hA.adFramedDeformationSpaceEquivCocycles₁ hβ hF hp x₀ hx₀).finrank_eq] at h
  exact h

/-- **The dimension of the framed deformation space over a surface**, for a compact structure
group: if the fundamental group of the base is that of the closed orientable surface of genus `g`,
then `dim T_fr + dim 𝔤 = 2g dim 𝔤 + dim H⁰_A(B; ad P)` for a flat connection `A`. -/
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

/-- **The first cohomology is finite-dimensional over a base with finitely generated fundamental
group**, for instance over a closed surface: `H¹_A(B; ad P)` is then finite-dimensional for a flat
connection `A`. -/
theorem finiteDimensional_of_fg (b₀ : B) [Group.FG (FundamentalGroup B b₀)] :
    FiniteDimensional ℝ (adCohomologyOne hβ hA) := by
  obtain ⟨x₀, hx₀⟩ := ManifoldTotalSpace.proj_surjective G P b₀
  have := adFramedDeformationSpace.finiteDimensional_of_fg hβ hA hF x₀ hx₀
  exact Module.Finite.of_surjective _ (adFramedDeformationSpace.toCohomologyOne_surjective hβ hA x₀)

include e

/-- **The Euler formula for a flat connection over a surface**, for an invariant form: if the
fundamental group of the base is that of the closed orientable surface of genus `g` and the Lie
algebra `𝔤` carries a nondegenerate `Ad`-invariant bilinear form, then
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
  have := finiteDimensional_of_fg hβ hA hF b₀
  have h := adFramedDeformationSpace.finrank_add_finrank_of_orientable_of_isInvariantForm
    hβ hA hF e hΦ hΦ' x₀ hx₀
  have h' := adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq hβ hA x₀ hF
  omega

/-- **The Euler formula for a flat connection over a surface**, for a compact structure group: if
the fundamental group of the base is that of the closed orientable surface of genus `g`, then
`dim H¹_A(B; ad P) + 2 dim 𝔤 = 2g dim 𝔤 + 2 dim H⁰_A(B; ad P)`, that is,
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
