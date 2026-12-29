/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.Integral
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient
public import TauCeti.Topology.VectorBundle.Associated.Circle.OrbitSpace.Rational

/-!
# Rational first Chern classes of orbifold quotients and free models

Let a compact Lie group `G` act smoothly and freely on a manifold `M`, and let `a : M → X` be a
continuous equivariant map to a compact Hausdorff, or more generally normal Hausdorff, `G`-space
`X` on which the action need not be free. The manifold `M ⧸ G` maps to the orbit space `X ⧸ G`. The
main case is `M = N × X` with `G` acting freely on `N`, when `(N × X) ⧸ G → X ⧸ G` is a finite Borel
model of `X` mapped to its orbit space.

A character `χ` which is torsion on the stabilizers of `X` has a rational first Chern class
`c₁^ℚ(X, χ) ∈ H²(X ⧸ G; ℚ)` (`TauCeti.OrbitCircle.rationalFirstChernClass`). This file shows that it
pulls back to `M ⧸ G` as the rational image of the integral first Chern class of the line bundle
`M ×_χ ℂ`, and so has the value

`⟨c₁^ℚ(X, χ), (a ⧸ G)_* z⟩ = ⟨c₁(M ×_χ ℂ), z⟩`

on the image of every class `z ∈ H₂(M ⧸ G; ℤ)`. It also shows that for a locally free action on a
compact manifold every character is torsion on the stabilizers, so that every orbifold line bundle
of a character has a rational first Chern class.

## Main results

* `TauCeti.IsTorsionOnStabilizers.of_isotropy_eq_bot`: for a locally free action of a compact Lie
  group on a compact manifold, every character is torsion on the stabilizers.
* `ProperSMul.singularCohomologyMap_rationalFirstChernClass_eq`: the pullback to `M ⧸ G`.
* `ProperSMul.integralKronecker_rationalFirstChernClass`: the values on classes from `M ⧸ G`.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapters 1 and 2.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
-/

public section

noncomputable section

open Bundle MulAction MulOpposite TauCeti
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

variable (I I') in
/-- **Locally free actions.** If a compact Lie group acts smoothly on a compact Hausdorff manifold
with trivial isotropy algebras, its stabilizers are finite, and every continuous character is
torsion on them. -/
theorem TauCeti.IsTorsionOnStabilizers.of_isotropy_eq_bot [CompactSpace M] [T2Space M]
    (h : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) (χ : G →ₜ* Circle) :
    IsTorsionOnStabilizers M χ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  have := properSMul_of_compactSpace G M
  exact .of_finite_stabilizer
    (fun x ↦ (ProperSMul.finite_stabilizer_of_isotropy_eq_bot I (h x)).to_subtype) χ

namespace ProperSMul

variable [I'.Boundaryless] [ProperSMul G M] [IsCancelSMul G M] {X : Type} [TopologicalSpace X]
  [NormalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {χ : G →ₜ* Circle}

variable (I I') in
/-- **The rational first Chern class on a free model.** Let `G` act smoothly and freely on `M`, and
let `a : M → X` be continuous and equivariant. The map `M ⧸ G → X ⧸ G` pulls the rational first
Chern class of a character `χ`, torsion on the stabilizers of `X`, back to the rational image of the
integral first Chern class of the line bundle `M ×_χ ℂ` over `M ⧸ G`. -/
theorem singularCohomologyMap_rationalFirstChernClass_eq (a : M →[G] X) (ha : Continuous a)
    (hχ : IsTorsionOnStabilizers X χ) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    letI := orbitRelFiberBundle I G I' M
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨_, a.continuous_orbitRelQuotientMap ha⟩) 2
        (OrbitCircle.rationalFirstChernClass hχ) =
      (TopCat.of (orbitRel.Quotient G M)).singularCohomologyRingCoefficientMap (Int.castRingHom ℚ) 2
        (TopCat.uliftIntegralCohomologyEquiv _ 2
          (PrincipalBundle.characterFirstChernClass (orbitRelFiber G M) χ)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let := orbitRelFiberBundle I G I' M
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  refine OrbitCircle.singularCohomologyMap_rationalFirstChernClass_eq_characterFirstChernClass hχ
    (orbitRelFiber G M) _ (F := fun p ↦ a ((LeftToRightAction.equiv G M).symm p.snd.val)) ?_ ?_ ?_
  · have h := (MapFiber.totalSpaceHomeomorph G (orbitRelFiber.proj G M)).continuous.congr
      fun p ↦ MapFiber.totalSpaceHomeomorph_apply p
    exact ha.comp (LeftToRightAction.continuous_equiv_symm.comp h)
  · rintro g ⟨q, p⟩
    rw [TotalSpace.smul_mk, MapFiber.coe_smul orbitRelFiber.proj_smul,
      LeftToRightAction.equiv_symm_smul, unop_op, map_smul]
  · rintro ⟨q, p, rfl⟩
    exact ((congrArg a.orbitRelQuotientMap (orbitRelFiber.proj_apply p)).trans
      (a.orbitRelQuotientMap_mk _)).symm

variable (I I') in
/-- **The values of the rational first Chern class on a free model.** Let `G` act smoothly and
freely on `M`, and let `a : M → X` be continuous and equivariant, inducing `q : M ⧸ G → X ⧸ G`. For
a character `χ` torsion on the stabilizers of `X` and a class `z ∈ H₂(M ⧸ G; ℤ)`, the value of the
rational first Chern class of `χ` on `q_* z` is the Chern number `⟨c₁(M ×_χ ℂ), z⟩`. -/
theorem integralKronecker_rationalFirstChernClass (a : M →[G] X) (ha : Continuous a)
    (hχ : IsTorsionOnStabilizers X χ)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (orbitRel.Quotient G M))) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    letI := orbitRelFiberBundle I G I' M
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    (TopCat.of (orbitRel.Quotient G X)).integralKronecker ℚ 2
        (OrbitCircle.rationalFirstChernClass hχ)
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom ⟨_, a.continuous_orbitRelQuotientMap ha⟩)).hom z) =
      ((((TopCat.of (orbitRel.Quotient G M)).singularKronecker ℤ 2
        (PrincipalBundle.characterFirstChernClass (orbitRelFiber G M) χ)).hom z).down : ℚ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [← TopCat.integralKronecker_naturality,
    singularCohomologyMap_rationalFirstChernClass_eq I I' a ha,
    TopCat.integralKronecker_singularCohomologyRingCoefficientMap]

end ProperSMul
