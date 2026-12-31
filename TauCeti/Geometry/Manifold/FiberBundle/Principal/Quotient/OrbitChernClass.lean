/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient
public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Exponent
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character.OrbitSpace

/-!
# Rational first Chern classes of orbit spaces read on bundles of orbits

Let a Lie group `G` act on a space `M`, not necessarily freely. A character `χ : G → U(1)` some
power of which has local equivariant maps on `M` has a rational first Chern class
`c₁(M; χ) = TauCeti.orbitRationalFirstChernClass M χ ∈ H²(M ⧸ G; ℚ)`; when `G` acts locally freely
on a manifold `M`, this is the class of the orbifold line bundle `M ×_χ ℂ`. This file compares it
with the integral first Chern classes of the honest principal bundles of orbits
`X → X ⧸ G` of free proper actions (`ProperSMul.orbitRelFiberBundle`) mapping to `M`.

* Let `G` act smoothly, properly and freely on `X`, and let `φ : X → M` be a continuous equivariant
  map. The pullback of `c₁(M; χ)` along `X ⧸ G → M ⧸ G` is the rational image of the integral first
  Chern class of the line bundle `X ×_χ ℂ`
  (`TauCeti.singularCohomologyMap_orbitRationalFirstChernClass_orbitRelFiber`).
* For `X = N × M`, with `G` and `M` compact and the action on `M` locally free, this identifies
  the class read on the finite Borel model `(N × M) ⧸ G` with the rational first Chern class of
  the orbifold bundle
  (`TauCeti.singularCohomologyMap_orbitProjContinuousMap_orbitRationalFirstChernClass`), and so
  computes the values of `c₁(M; χ)` on classes pushed forward from the Borel model
  (`TauCeti.singularKronecker_orbitRationalFirstChernClass_map_orbitProjContinuousMap`).

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapters 1 and 2.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function MulOpposite ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]

section Comparison

variable {X : Type} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [MulAction G X]
  [ContMDiffSMul I I' ∞ G X] [ProperSMul G X] [IsCancelSMul G X]
  {M : Type} [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]

variable (I I') in
/-- **The rational first Chern class of an orbit space on an honest principal bundle.** Let a Lie
group `G` act smoothly, properly and freely on `X`, and let `φ : X → M` be a continuous
`G`-equivariant map to a space on which `G` need not act freely. If some power `χᵏ` with `k ≠ 0` has
local equivariant maps on `M`, then the pullback of the rational first Chern class `c₁(M; χ)` along
`X ⧸ G → M ⧸ G` is the image in `H²(X ⧸ G; ℚ)` of the first Chern class of the line bundle
`X ×_χ ℂ`. -/
theorem singularCohomologyMap_orbitRationalFirstChernClass_orbitRelFiber {χ : G →ₜ* Circle} {k : ℕ}
    (hk : k ≠ 0) (h : HasLocalEquivariantMaps M ((χ : G →* Circle) ^ k)) (φ : X →[G] M)
    (hφ : Continuous φ) :
    letI := orbitRelFiberBundle I G I' X
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := X)
    TopCat.singularCohomologyMap (TopCat.ofHom
        ⟨φ.orbitRelQuotientMap, φ.continuous_orbitRelQuotientMap hφ⟩) 2
        (orbitRationalFirstChernClass M χ) =
      TopCat.singularCohomologyIntegralToRational _ 2
        (PrincipalBundle.characterFirstChernClass (orbitRelFiber G X) χ) := by
  let _ := orbitRelFiberBundle I G I' X
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := X)
  refine PrincipalBundle.singularCohomologyMap_orbitRationalFirstChernClass (orbitRelFiber G X) hk h
    (φ := fun p ↦ φ ((LeftToRightAction.equiv G X).symm p.snd.val))
    (hφ.comp (LeftToRightAction.continuous_equiv_symm.comp
      ((MapFiber.totalSpaceHomeomorph G (orbitRelFiber.proj G X)).continuous.congr
        MapFiber.totalSpaceHomeomorph_apply))) (fun b p g ↦ ?_) fun p ↦ ?_
  · exact (congrArg (φ ∘ (LeftToRightAction.equiv G X).symm)
      (MapFiber.coe_smul orbitRelFiber.proj_smul (op g) p)).trans (map_smul φ g⁻¹ _)
  · exact (φ.orbitRelQuotientMap_mk _).symm.trans (congrArg φ.orbitRelQuotientMap
      ((orbitRelFiber.proj_apply _).symm.trans p.snd.property))

end Comparison

section Borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  (N : Type) [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [MulAction G N]
  [ContMDiffSMul I J ∞ G N] [ProperSMul G N] [IsCancelSMul G N] [T2Space M]
  [I.Boundaryless] [CompactSpace G] [CompactSpace M]

/-- **The class read on a finite Borel model is the rational first Chern class of the orbifold
bundle.** Let a compact Lie group `G` act smoothly and locally freely on a compact manifold `M`, and
smoothly, properly and freely on `N`. For every character `χ` of `G`, the pullback along
`(N × M) ⧸ G → M ⧸ G` of the rational first Chern class of `χ` on the orbifold `M ⧸ G` is the image
in `H²((N × M) ⧸ G; ℚ)` of the integral first Chern class of the line bundle `(N × M) ×_χ ℂ`. -/
theorem singularCohomologyMap_orbitProjContinuousMap_orbitRationalFirstChernClass
    (hfree : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (χ : G →ₜ* Circle) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    letI := orbitRelFiberBundle I G (J.prod I') (N × M)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
    TopCat.singularCohomologyMap (TopCat.ofHom (BalancedProduct.orbitProjContinuousMap G N M)) 2
        (orbitRationalFirstChernClass M χ) =
      TopCat.singularCohomologyIntegralToRational _ 2
        (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × M)) χ) := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  obtain ⟨k, hk, hkχ⟩ := exists_ne_zero_forall_hasLocalEquivariantMaps_pow hfree
  have hsnd : BalancedProduct.orbitProjContinuousMap G N M =
      ⟨(MulActionHom.snd G N M).orbitRelQuotientMap,
        (MulActionHom.snd G N M).continuous_orbitRelQuotientMap continuous_snd⟩ :=
    ContinuousMap.ext <| BalancedProduct.ind fun n x ↦
      (BalancedProduct.orbitProjContinuousMap_mk n x).trans
        ((MulActionHom.snd G N M).orbitRelQuotientMap_mk (n, x)).symm
  rw [hsnd]
  exact singularCohomologyMap_orbitRationalFirstChernClass_orbitRelFiber I (J.prod I') hk (hkχ χ)
    (MulActionHom.snd G N M) continuous_snd

/-- **Values of the rational first Chern class on classes from a Borel model.** Let `G` and `M` be
compact, let `G` act smoothly and locally freely on `M`, and let `G` act smoothly, properly and
freely on `N`. The value of the rational first Chern class of `χ` on the image in `H₂(M ⧸ G; ℤ)` of
a class `z ∈ H₂((N × M) ⧸ G; ℤ)` is the integer `⟨c₁((N × M) ×_χ ℂ), z⟩`. -/
theorem singularKronecker_orbitRationalFirstChernClass_map_orbitProjContinuousMap
    (hfree : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (χ : G →ₜ* Circle) (z : secondHomology (MulAction.orbitRel.Quotient G (N × M))) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    letI := orbitRelFiberBundle I G (J.prod I') (N × M)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
    ((TopCat.of (MulAction.orbitRel.Quotient G M)).singularKronecker ℤ 2
        (orbitRationalFirstChernClass M χ)).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (BalancedProduct.orbitProjContinuousMap G N M))).hom z) =
      (((TopCat.of (MulAction.orbitRel.Quotient G (N × M))).singularKronecker ℤ 2
        (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × M)) χ)).hom z).down := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  let _ := orbitRelFiberBundle I G (J.prod I') (N × M)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
  rw [← TopCat.singularKronecker_singularCohomologyIntegralToRational,
    ← singularCohomologyMap_orbitProjContinuousMap_orbitRationalFirstChernClass J N hfree χ,
    TopCat.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply]

end Borel

end TauCeti
