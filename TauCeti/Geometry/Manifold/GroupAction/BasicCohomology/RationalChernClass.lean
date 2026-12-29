/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology.Borel
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character.OrbitSpace
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Exponent

/-!
# Curvature classes and rational first Chern classes of orbifold principal bundles

Let a compact Lie group `G` act smoothly and locally freely on a compact manifold `M`. The orbit
space `M ⧸ G` is an orbifold and `M → M ⧸ G` is a principal `G`-bundle in the sense of orbifolds. A
character `χ : G → U(1)` has a rational first Chern class
`c₁(M; χ) = TauCeti.orbitRationalFirstChernClass M χ ∈ H²(M ⧸ G; ℚ)`, that of the orbifold line
bundle `M ×_χ ℂ`. This file compares it with two other descriptions of the characteristic classes of
the bundle.

* **Honest principal bundles.** Let `G` act smoothly, properly and freely on `X`, and let
  `φ : X → M` be a continuous equivariant map. The pullback of `c₁(M; χ)` along `X ⧸ G → M ⧸ G` is
  the rational image of the integral first Chern class of the line bundle `X ×_χ ℂ`
  (`TauCeti.singularCohomologyMap_orbitRationalFirstChernClass_orbitRelFiber`). For `X = N × M` this
  identifies the class read on the finite Borel model `(N × M) ⧸ G` with the rational first Chern
  class of the orbifold bundle
  (`TauCeti.singularCohomologyMap_borelProjection_orbitRationalFirstChernClass`).
* **Curvature.** Let `A` be a connection form of the action, a `𝔤`-valued one-form with
  `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ`, and let `ν = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of
  the real weights `L_χ = Im (dχ)` of characters. For every class `z ∈ H₂((N × M) ⧸ G; ℤ)` of a
  Borel model, with image `pr_* z ∈ H₂(M ⧸ G; ℤ)`,

  `∫_z [⟨ν, dA⟩] = -2π ∑ᵢ tᵢ ⟨c₁(M; χᵢ), pr_* z⟩`

  (`TauCeti.basicCohomology.borelAreaHom_curvaturePairing_eq_orbitRationalFirstChernClass`). This is
  rank-one Chern–Weil theory for the orbifold bundle `M → M ⧸ G`: the right-hand side involves
  only the rational cohomology of the orbit space `M ⧸ G`, and the Borel model enters only through
  the homology classes on which the two sides are evaluated.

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

/-- **A connection form forces local freeness.** If a one-form `A` with values in the Lie algebra
satisfies `A(ξ_M) = -ξ` at `x`, then the isotropy algebra of the action at `x` is trivial. -/
theorem isotropy_eq_bot_of_apply_fundamentalVectorField_eq_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
    [ContMDiffSMul I I' ∞ G M] {A : SmoothForm I' M E 1} {x : M}
    (hA : ∀ ξ : GroupLieAlgebra I G, A.val x ![fundamentalVectorField I' ξ x] = -ξ) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  refine (LieSubalgebra.eq_bot_iff _).2 fun ξ hξ ↦ ?_
  rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply] at hξ
  have h := hA ξ
  rw [hξ, (A.val x).map_coord_zero 0 rfl] at h
  exact neg_eq_zero.1 h.symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]

/-! ### Comparison with honest principal bundles -/

variable (G) in
/-- The projection `(N × M) ⧸ G → M ⧸ G`, `[n, x] ↦ [x]`, from the orbit space of the diagonal
action onto that of the second factor. When `N` is a free `G`-space it is the comparison map from
the corresponding model of the Borel construction of `M` to the orbit space of `M`. -/
def borelProjection (N M : Type*) [TopologicalSpace N] [MulAction G N] [TopologicalSpace M]
    [MulAction G M] : C(MulAction.orbitRel.Quotient G (N × M), MulAction.orbitRel.Quotient G M) :=
  ⟨(MulActionHom.snd G N M).orbitRelQuotientMap,
    (MulActionHom.snd G N M).continuous_orbitRelQuotientMap continuous_snd⟩

omit [TopologicalSpace G] in
@[simp]
theorem borelProjection_mk {N M : Type*} [TopologicalSpace N] [MulAction G N] [TopologicalSpace M]
    [MulAction G M] (p : N × M) :
    borelProjection G N M (Quotient.mk _ p) = Quotient.mk _ p.2 :=
  (MulActionHom.snd G N M).orbitRelQuotientMap_mk p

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
      TopCat.integralToRational _ 2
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
theorem singularCohomologyMap_borelProjection_orbitRationalFirstChernClass
    (hfree : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (χ : G →ₜ* Circle) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    letI := orbitRelFiberBundle I G (J.prod I') (N × M)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
    TopCat.singularCohomologyMap (TopCat.ofHom (borelProjection G N M)) 2
        (orbitRationalFirstChernClass M χ) =
      TopCat.integralToRational _ 2
        (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × M)) χ) := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  obtain ⟨k, hk, hkχ⟩ := exists_ne_zero_forall_hasLocalEquivariantMaps_pow hfree
  exact singularCohomologyMap_orbitRationalFirstChernClass_orbitRelFiber I (J.prod I') hk (hkχ χ)
    (MulActionHom.snd G N M) continuous_snd

/-- **Values of the rational first Chern class on classes from a Borel model.** For a locally free
action on `M`, the value of the rational first Chern class of `χ` on the image in `H₂(M ⧸ G; ℤ)` of
a class `z ∈ H₂((N × M) ⧸ G; ℤ)` is the integer `⟨c₁((N × M) ×_χ ℂ), z⟩`. -/
theorem singularKronecker_orbitRationalFirstChernClass_map_borelProjection
    (hfree : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (χ : G →ₜ* Circle) (z : secondHomology (MulAction.orbitRel.Quotient G (N × M))) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    letI := orbitRelFiberBundle I G (J.prod I') (N × M)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
    ((TopCat.of (MulAction.orbitRel.Quotient G M)).singularKronecker ℤ 2
        (orbitRationalFirstChernClass M χ)).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (borelProjection G N M))).hom z) =
      (((TopCat.of (MulAction.orbitRel.Quotient G (N × M))).singularKronecker ℤ 2
        (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × M)) χ)).hom z).down := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  let _ := orbitRelFiberBundle I G (J.prod I') (N × M)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
  rw [← TopCat.singularKronecker_integralToRational,
    ← singularCohomologyMap_borelProjection_orbitRationalFirstChernClass J N hfree χ,
    TopCat.singularKronecker_naturality]
  rfl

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
                (TopCat.ofHom (borelProjection G N M))).hom z) : ℚ)) := by
  have hfree (x : M) := isotropy_eq_bot_of_apply_fundamentalVectorField_eq_neg (hA x)
  rw [basicCohomology.borelAreaHom_curvaturePairing J N hAinv hA s χ t hνχ z]
  simp only [singularKronecker_orbitRationalFirstChernClass_map_borelProjection J N hfree,
    Rat.cast_intCast]

end Borel

end TauCeti
