/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.OrbitChernClass
public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology.Borel
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection

/-!
# Curvature classes and rational first Chern classes of orbifold principal bundles

Let a compact Lie group `G` act smoothly and locally freely on a compact manifold `M`. The orbit
space `M ⧸ G` is an orbifold and `M → M ⧸ G` is a principal `G`-bundle in the sense of orbifolds. A
character `χ : G → U(1)` has a rational first Chern class
`c₁(M; χ) = TauCeti.orbitRationalFirstChernClass M χ ∈ H²(M ⧸ G; ℚ)`, that of the orbifold line
bundle `M ×_χ ℂ`. This file computes it from curvature.

Let `A` be a connection form of the action, a `𝔤`-valued one-form with `(g • ·)^* A = Ad(g) ∘ A`
and `A(ξ_M) = -ξ`, and let `ν = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of the real weights
`L_χ = Im (dχ)` of characters. For every class `z ∈ H₂((N × M) ⧸ G; ℤ)` of a Borel model, with
image `pr_* z ∈ H₂(M ⧸ G; ℤ)`,

`∫_z [⟨ν, dA⟩] = -2π ∑ᵢ tᵢ ⟨c₁(M; χᵢ), pr_* z⟩`

(`TauCeti.basicCohomology.borelAreaHom_curvaturePairing_eq_orbitRationalFirstChernClass`). This is
rank-one Chern–Weil theory for the orbifold bundle `M → M ⧸ G`: the right-hand side involves only
the rational cohomology of the orbit space `M ⧸ G`, and the Borel model enters only through the
homology classes on which the two sides are evaluated. The proof combines the integral version on
the Borel model (`TauCeti.basicCohomology.borelAreaHom_curvaturePairing`) with the comparison of
`c₁(M; χ)` with the integral first Chern class of the line bundle `(N × M) ×_χ ℂ`
(`TauCeti.singularKronecker_orbitRationalFirstChernClass_map_orbitProjContinuousMap`, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.OrbitChernClass`).

The existence of a connection form already forces the action to be locally free
(`TauCeti.isotropy_eq_bot_of_apply_fundamentalVectorField_eq_neg`).

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapters 1 and 2.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §§3–4 (Chern classes from curvature).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function MulOpposite ProperSMul
open scoped ContDiff Manifold Real

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]

section Borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  (N : Type) [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [MulAction G N]
  [ContMDiffSMul I J ∞ G N] [ProperSMul G N] [IsCancelSMul G N] [T2Space M]
  [I.Boundaryless] [CompactSpace G] [CompactSpace M]

/-- **Chern–Weil theory for the orbifold principal bundle of a locally free action.** Let a compact
Lie group `G` act smoothly on a compact manifold `M`, with a connection form `A`: a `𝔤`-valued
one-form with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ`. Let `G` act smoothly, properly and freely
on `N`, with `(N × M) ⧸ G` compact, and let `ν = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of the real
weights of finitely many continuous characters `χᵢ : G → U(1)`. Then for every class
`z ∈ H₂((N × M) ⧸ G; ℤ)`, with image `pr_* z ∈ H₂(M ⧸ G; ℤ)`,

`∫_z [⟨ν, dA⟩] = -2π ∑ᵢ tᵢ ⟨c₁(M; χᵢ), pr_* z⟩`,

where `c₁(M; χ) ∈ H²(M ⧸ G; ℚ)` is the rational first Chern class of the orbifold line bundle
`M ×_χ ℂ`. -/
theorem basicCohomology.borelAreaHom_curvaturePairing_eq_orbitRationalFirstChernClass
    [CompactSpace (MulAction.orbitRel.Quotient G (N × M))]
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {A : SmoothForm I' M E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hνχ : (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I)
    (z : secondHomology (MulAction.orbitRel.Quotient G (N × M))) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    basicCohomology.borelAreaHom I G I' M J N (basicCohomology.curvaturePairing ν
        (Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight hνχ) A hAinv hA) z =
      -(2 * π * ∑ i ∈ s, t i *
        (((TopCat.of (MulAction.orbitRel.Quotient G M)).singularKronecker ℤ 2
          (orbitRationalFirstChernClass M (χ i))).hom
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map
                (TopCat.ofHom (BalancedProduct.orbitProjContinuousMap G N M))).hom z) : ℚ)) := by
  have hfree (x : M) := isotropy_eq_bot_of_apply_fundamentalVectorField_eq_neg (hA x)
  rw [basicCohomology.borelAreaHom_curvaturePairing J N hAinv hA s χ t hνχ z]
  simp only [singularKronecker_orbitRationalFirstChernClass_map_orbitProjContinuousMap J N hfree,
    Rat.cast_intCast]

end Borel

end TauCeti
