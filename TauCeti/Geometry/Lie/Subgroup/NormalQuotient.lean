/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Quotient
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.GroupTheory.GroupAction.Effective
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Quotient
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Lie.Subgroup.Quotient.LieAlgebra
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Quotients of Lie groups by closed normal subgroups

Let `N` be a closed normal subgroup of a finite-dimensional real Lie group `G` with boundaryless
model. The homogeneous space `G ⧸ N` is a smooth manifold for the charts
`Subgroup.quotientChartedSpaceOfIsClosed`, and the projection `π : G → G ⧸ N` is a surjective
smooth submersion (`Subgroup.isSubmersion_quotientMk`). This file shows that the group structure
of `G ⧸ N` is smooth, and describes its Lie algebra and its actions.

* **The quotient Lie group.** Multiplication and inversion of `G ⧸ N` are smooth
  (`Subgroup.lieGroup_quotientOfIsClosed`): composed with the submersions `π × π` and `π` they are
  `π` composed with the multiplication and the inversion of `G`, and smoothness descends along
  surjective submersions (`Manifold.IsSubmersion.lieGroup`). So `π` is a smooth homomorphism
  (`Subgroup.quotientMkSmoothHom`).
* **Descent of homomorphisms.** A smooth homomorphism `φ : G → G'` vanishing on `N` factors
  through a smooth homomorphism `G ⧸ N → G'` (`Subgroup.quotientLiftSmoothHom`), and uniquely so
  (`Subgroup.eq_quotientLiftSmoothHom`).
* **The first isomorphism theorem.** A surjective smooth homomorphism `φ : G → G'` of
  finite-dimensional Lie groups with surjective Lie map induces a diffeomorphism `G ⧸ ker φ ≃ G'`
  (`Subgroup.quotientKerDiffeomorph`), since the Lie map of the descended homomorphism is injective
  (`Subgroup.injective_lieMap_quotientLiftSmoothHom`). Such a homomorphism is a submersion
  (`ContMDiffMonoidMorphism.isSubmersion_of_surjective_lieMap`, in
  `TauCeti.Geometry.Lie.Submersion`), `dim G' + dim N = dim G` for its
  kernel `N` (`Subgroup.finrank_add_finrank_lieSubalgebraOfSubgroup_of_ker_eq`), and the kernel of
  its differential at `g` is the tangent space `𝔫 · g` of the coset `N g`
  (`Subgroup.ker_mfderiv_eq_orbitTangent_of_ker_eq`).
* **The Lie algebra.** The Lie map of `π`, its differential at the identity read on
  left-invariant derivations, is surjective
  (`Subgroup.surjective_lieMap_quotientMkSmoothHom`), and its kernel is the Lie algebra
  `𝔫 = TauCeti.Lie.lieSubalgebraOfSubgroup N` of `N`
  (`Subgroup.lieMap_quotientMkSmoothHom_eq_zero_iff`,
  `Subgroup.toLieSubalgebra_ker_lieMap_quotientMkSmoothHom`). Together these identify the Lie
  algebra of `G ⧸ N` with the quotient `𝔤 ⧸ 𝔫` through the Lie map of `π`
  (`Subgroup.quotientLieAlgebraEquiv`).
* **The tangent Lie algebras.** On the tangent spaces at the identity, the differentials
  `dι : Lie(N) → 𝔤` of the inclusion, for any embedded-Lie-subgroup structure on `N`, and
  `dπ : 𝔤 → Lie(G ⧸ N)` of the projection form a short exact sequence: `dι` is injective
  (`TauCeti.Lie.EmbeddedLieSubgroupData.injective_mfderiv_subtypeVal`), `ker dπ = range dι`
  (`Subgroup.ker_groupLieAlgebraMap_mk'`) and `dπ` is surjective
  (`Subgroup.surjective_groupLieAlgebraMap_mk'`). The same holds for any surjective smooth
  homomorphism `φ` with surjective Lie map and kernel `N` in place of `π`: `ker dφ = range dι`
  (`Subgroup.ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype`). Surjectivity of the Lie
  map is surjectivity of `dφ`
  (`ContMDiffMonoidMorphism.surjective_lieMap_of_surjective_groupLieAlgebraMap`), and then the
  models of `G'` and of `N` have dimensions adding up to `dim G`
  (`Subgroup.finrank_add_finrank_of_ker_eq`). Consequently `N` acts
  trivially on `𝔤 ⧸ 𝔫`: `Ad_n ξ - ξ ∈ 𝔫` for `n ∈ N`
  (`Subgroup.adjointContinuousLinearMap_sub_self_mem_range_groupLieAlgebraMap_subtype`). For a
  smooth action of `G`, the orbit directions of `N` at `x` are the values `ξ_M(x)` with `dφ ξ = 0`
  (`Subgroup.orbitTangent_fundamental_eq_map_ker_groupLieAlgebraMap`).
* **The residual action.** Let `G` act smoothly on a boundaryless manifold `M`, with `N` acting
  freely and properly. By the quotient manifold theorem the orbit space `M ⧸ N` is a smooth
  manifold (`Subgroup.orbitRelQuotientChartedSpaceOfIsClosed`,
  `Subgroup.isManifold_orbitRelQuotientOfIsClosed`) and the orbit projection is a submersion
  (`Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed`). As `N` is normal, `G ⧸ N` acts on
  `M ⧸ N` through representatives (`MulAction.orbitRel.Quotient.instMulActionQuotientGroup`), and
  this residual action is smooth (`Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed`).
* **The faithful quotient of an action.** If `G` acts smoothly on `M` and the kernel `K` of the
  action is closed, as it is when `M` is Hausdorff (`TauCeti.isClosed_ker_toPermHom`), the
  quotient Lie group `G ⧸ K` acts smoothly and faithfully on `M` by `[g] • x = g • x`
  (`TauCeti.contMDiffSMul_quotientKerToPermHom`), with the same orbit directions as `G`
  (`TauCeti.orbitTangent_fundamental_quotientKerToPermHom`).

These are the groups and actions of symplectic reduction in stages: for a Hamiltonian action of
`G` and a closed normal subgroup `N`, the residual group `G ⧸ N`, with Lie algebra `𝔤 ⧸ 𝔫`, acts on
the space reduced by `N`. Quotients of tori by closed subgroups, such as the residual torus of
Delzant's construction, are further examples.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapter 21 (the
  homogeneous space construction theorem, and quotients of Lie groups by closed normal subgroups).
* J. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007 (the residual action of `G ⧸ N` on the
  space reduced by a normal subgroup).
-/

public section

noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {N : Subgroup G}

/-! ### The quotient Lie group -/

/-- **The quotient of a Lie group by a closed normal subgroup is a Lie group**, for the charts
`Subgroup.quotientChartedSpaceOfIsClosed`, since the projection `G → G ⧸ N` is a surjective
submersion (`Manifold.IsSubmersion.lieGroup`). -/
theorem lieGroup_quotientOfIsClosed [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    LieGroup 𝓘(ℝ, QuotientModelSpace I N) ∞ (G ⧸ N) :=
  letI := quotientChartedSpaceOfIsClosed I hN
  haveI := isManifold_quotientOfIsClosed (I := I) hN
  (isSubmersion_quotientMk (I := I) hN).lieGroup (QuotientGroup.mk' N) QuotientGroup.mk_surjective

variable (I) in
/-- The projection `G → G ⧸ N` onto the quotient by a closed normal subgroup, as a smooth
homomorphism. -/
def quotientMkSmoothHom [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    ContMDiffMonoidMorphism I 𝓘(ℝ, QuotientModelSpace I N) ∞ G (G ⧸ N) :=
  letI := quotientChartedSpaceOfIsClosed I hN
  { QuotientGroup.mk' N with contMDiff_toFun := contMDiff_quotientMk hN }

/-- The smooth projection onto `G ⧸ N` is the quotient map. -/
@[simp]
theorem coe_quotientMkSmoothHom [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    ⇑(quotientMkSmoothHom I hN) = (QuotientGroup.mk : G → G ⧸ N) :=
  (rfl)

/-- The smooth projection onto `G ⧸ N` is the quotient homomorphism. -/
@[simp]
theorem toMonoidHom_quotientMkSmoothHom [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    (quotientMkSmoothHom I hN).toMonoidHom = QuotientGroup.mk' N :=
  (rfl)

section Lift

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']

/-- **Smooth homomorphisms descend to the quotient Lie group.** The smooth homomorphism
`G ⧸ N → G'` through which a smooth homomorphism `φ : G → G'` vanishing on the closed normal
subgroup `N` factors. -/
def quotientLiftSmoothHom [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : N ≤ φ.toMonoidHom.ker) :
    letI := quotientChartedSpaceOfIsClosed I hN
    ContMDiffMonoidMorphism 𝓘(ℝ, QuotientModelSpace I N) I' ∞ (G ⧸ N) G' :=
  letI := quotientChartedSpaceOfIsClosed I hN
  { QuotientGroup.lift N φ.toMonoidHom hφ with
    contMDiff_toFun := ((isSubmersion_quotientMk (I := I) hN).contMDiff_comp_iff
      QuotientGroup.mk_surjective le_rfl).1 φ.contMDiff_toFun }

/-- The descended homomorphism sends the class of `g` to `φ g`. -/
@[simp]
theorem quotientLiftSmoothHom_mk [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : N ≤ φ.toMonoidHom.ker) (g : G) :
    letI := quotientChartedSpaceOfIsClosed I hN
    quotientLiftSmoothHom hN φ hφ (g : G ⧸ N) = φ g :=
  (rfl)

/-- The descended smooth homomorphism is `QuotientGroup.lift` as a monoid homomorphism. -/
@[simp]
theorem toMonoidHom_quotientLiftSmoothHom [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : N ≤ φ.toMonoidHom.ker) :
    letI := quotientChartedSpaceOfIsClosed I hN
    (quotientLiftSmoothHom hN φ hφ).toMonoidHom = QuotientGroup.lift N φ.toMonoidHom hφ :=
  (rfl)

/-- The descended homomorphism composed with the projection onto `G ⧸ N` is `φ`. -/
@[simp]
theorem quotientLiftSmoothHom_comp_quotientMkSmoothHom [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : N ≤ φ.toMonoidHom.ker) :
    letI := quotientChartedSpaceOfIsClosed I hN
    (quotientLiftSmoothHom hN φ hφ).comp (quotientMkSmoothHom I hN) = φ := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  exact DFunLike.ext _ _ fun g ↦ by
    rw [ContMDiffMonoidMorphism.coe_comp, comp_apply, coe_quotientMkSmoothHom,
      quotientLiftSmoothHom_mk]

/-- The homomorphism descended from `φ` to the quotient by its kernel is injective. -/
theorem injective_quotientLiftSmoothHom [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N) :
    letI := quotientChartedSpaceOfIsClosed I hN
    Injective (quotientLiftSmoothHom hN φ hφ.ge) := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  rw [← ContMDiffMonoidMorphism.coe_toMonoidHom, toMonoidHom_quotientLiftSmoothHom]
  exact (QuotientGroup.injective_lift_iff _ _ _).2 hφ.symm

/-- **Uniqueness of the descended homomorphism.** A smooth homomorphism `G ⧸ N → G'` that sends
the class of every `g` to `φ g` is `Subgroup.quotientLiftSmoothHom`. -/
theorem eq_quotientLiftSmoothHom [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : N ≤ φ.toMonoidHom.ker) :
    letI := quotientChartedSpaceOfIsClosed I hN
    ∀ ψ : ContMDiffMonoidMorphism 𝓘(ℝ, QuotientModelSpace I N) I' ∞ (G ⧸ N) G',
      (∀ g : G, ψ g = φ g) → ψ = quotientLiftSmoothHom hN φ hφ := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  intro ψ hψ
  refine DFunLike.ext _ _ fun x ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact hψ g

end Lift

/-! ### The Lie algebra of the quotient -/

/-- **The kernel of the Lie map of the projection onto `G ⧸ N` is the Lie algebra of `N`**, the
Lie subalgebra `TauCeti.Lie.lieSubalgebraOfSubgroup N` of the Lie algebra of `G`. -/
theorem lieMap_quotientMkSmoothHom_eq_zero_iff [N.Normal] (hN : IsClosed (N : Set G))
    (D : LeftInvariantDerivation I G) :
    letI := quotientChartedSpaceOfIsClosed I hN
    haveI := lieGroup_quotientOfIsClosed (I := I) hN
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    lieMap (quotientMkSmoothHom I hN) D = 0 ↔ D ∈ Lie.lieSubalgebraOfSubgroup (I := I) N := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  have := lieGroup_quotientOfIsClosed (I := I) hN
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space (G ⧸ N) := 𝓘(ℝ, QuotientModelSpace I N).t2Space_of_lieGroup ∞
  let e' := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, QuotientModelSpace I N)) (n := ∞) (by simp)
      (1 : G ⧸ N))
  -- Read at the identity, the Lie map of `π` is the differential of `π`.
  have hπ : e' (lieMap (quotientMkSmoothHom I hN) D) =
      mfderiv I 𝓘(ℝ, QuotientModelSpace I N) (QuotientGroup.mk : G → G ⧸ N) 1
        (leftInvariantDerivationLieEquivGroupLieAlgebra
          BoundarylessManifold.isInteriorPoint D) :=
    leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap (quotientMkSmoothHom I hN) D
  rw [← map_eq_zero_iff e' e'.injective, hπ, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  exact mfderiv_quotientMk_one_eq_zero_iff hN

/-- **The kernel of the Lie map of the projection onto `G ⧸ N` is the Lie algebra of `N`**, as an
equality of Lie subalgebras of the Lie algebra of `G`. -/
theorem toLieSubalgebra_ker_lieMap_quotientMkSmoothHom [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    haveI := lieGroup_quotientOfIsClosed (I := I) hN
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    (lieMap (quotientMkSmoothHom I hN)).ker.toLieSubalgebra =
      Lie.lieSubalgebraOfSubgroup (I := I) N := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  have := lieGroup_quotientOfIsClosed (I := I) hN
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  ext D
  exact LieHom.mem_ker.trans (lieMap_quotientMkSmoothHom_eq_zero_iff hN D)

/-- **The Lie map of the projection onto `G ⧸ N` is surjective.** With
`Subgroup.lieMap_quotientMkSmoothHom_eq_zero_iff`, it identifies the Lie algebra of `G ⧸ N` with
the quotient of the Lie algebra of `G` by that of `N`. -/
theorem surjective_lieMap_quotientMkSmoothHom [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    haveI := lieGroup_quotientOfIsClosed (I := I) hN
    Surjective (lieMap (quotientMkSmoothHom I hN)) := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  have := lieGroup_quotientOfIsClosed (I := I) hN
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space (G ⧸ N) := 𝓘(ℝ, QuotientModelSpace I N).t2Space_of_lieGroup ∞
  have := FiniteDimensional.completeSpace ℝ E
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  let e' := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, QuotientModelSpace I N)) (n := ∞) (by simp)
      (1 : G ⧸ N))
  intro D'
  obtain ⟨w, hw⟩ := (isSubmersion_quotientMk (I := I) hN).surjective_mfderiv (by simp) 1 (e' D')
  refine ⟨e.symm w, e'.injective ?_⟩
  -- Read at the identity, the Lie map of `π` is the differential of `π`.
  have hπ : e' (lieMap (quotientMkSmoothHom I hN) (e.symm w)) =
      mfderiv I 𝓘(ℝ, QuotientModelSpace I N) (QuotientGroup.mk : G → G ⧸ N) 1 (e (e.symm w)) :=
    leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap (quotientMkSmoothHom I hN) (e.symm w)
  rw [LieEquiv.apply_symm_apply, hw] at hπ
  exact hπ

variable (I) in
/-- **The Lie algebra of `G ⧸ N` is the quotient `𝔤 ⧸ 𝔫`**: the Lie map of the projection onto
`G ⧸ N` induces an isomorphism from the quotient of the Lie algebra of `G` by its kernel, which is
the Lie algebra of `N` (`Subgroup.toLieSubalgebra_ker_lieMap_quotientMkSmoothHom`). -/
def quotientLieAlgebraEquiv [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    haveI := lieGroup_quotientOfIsClosed (I := I) hN
    (LeftInvariantDerivation I G ⧸ (lieMap (quotientMkSmoothHom I hN)).ker) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, QuotientModelSpace I N) (G ⧸ N) :=
  letI := quotientChartedSpaceOfIsClosed I hN
  haveI := lieGroup_quotientOfIsClosed (I := I) hN
  (lieMap (quotientMkSmoothHom I hN)).quotKerEquivOfSurjective
    (surjective_lieMap_quotientMkSmoothHom hN)

/-- The identification of the Lie algebra of `G ⧸ N` with `𝔤 ⧸ 𝔫` sends the class of `D` to its
image under the Lie map of the projection. -/
@[simp]
theorem quotientLieAlgebraEquiv_apply_mk [N.Normal] (hN : IsClosed (N : Set G))
    (D : LeftInvariantDerivation I G) :
    letI := quotientChartedSpaceOfIsClosed I hN
    haveI := lieGroup_quotientOfIsClosed (I := I) hN
    quotientLieAlgebraEquiv I hN (LieSubmodule.Quotient.mk D) =
      lieMap (quotientMkSmoothHom I hN) D :=
  LieHom.quotKerEquivOfSurjective_apply_mk _ _ D

/-! ### The first isomorphism theorem -/

section FirstIsomorphism

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

/-- The Lie map of the descended homomorphism sends the image of `D` under the Lie map of the
projection onto `G ⧸ N` to the image of `D` under the Lie map of `φ`. -/
@[simp]
theorem lieMap_quotientLiftSmoothHom_lieMap_quotientMkSmoothHom [N.Normal]
    (hN : IsClosed (N : Set G)) (φ : ContMDiffMonoidMorphism I I' ∞ G G')
    (hφ : N ≤ φ.toMonoidHom.ker) (D : LeftInvariantDerivation I G) :
    letI := quotientChartedSpaceOfIsClosed I hN
    haveI := lieGroup_quotientOfIsClosed (I := I) hN
    lieMap (quotientLiftSmoothHom hN φ hφ) (lieMap (quotientMkSmoothHom I hN) D) = lieMap φ D := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  have := lieGroup_quotientOfIsClosed (I := I) hN
  rw [← LieHom.comp_apply, ← lieMap_comp, quotientLiftSmoothHom_comp_quotientMkSmoothHom]

/-- **A homomorphism descended to the quotient by its kernel has injective Lie map.** If `N` is
the kernel of a smooth homomorphism `φ : G → G'`, then the Lie map of the descended homomorphism
`G ⧸ N → G'` is injective. -/
theorem injective_lieMap_quotientLiftSmoothHom [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N) :
    letI := quotientChartedSpaceOfIsClosed I hN
    haveI := lieGroup_quotientOfIsClosed (I := I) hN
    Injective (lieMap (quotientLiftSmoothHom hN φ hφ.ge)) := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  have := lieGroup_quotientOfIsClosed (I := I) hN
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space G' := I'.t2Space_of_lieGroup ∞
  refine (injective_iff_map_eq_zero _).2 fun X hX ↦ ?_
  obtain ⟨D, rfl⟩ := surjective_lieMap_quotientMkSmoothHom hN X
  rw [lieMap_quotientLiftSmoothHom_lieMap_quotientMkSmoothHom] at hX
  refine (lieMap_quotientMkSmoothHom_eq_zero_iff hN D).2 ?_
  refine Lie.mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_
  rw [← hφ, MonoidHom.mem_ker]
  simp [map_lieExp, hX]

variable (I) in
/-- **The first isomorphism theorem for Lie groups.** A surjective smooth homomorphism
`φ : G → G'` of finite-dimensional Lie groups whose Lie map is surjective, that is, which is a
submersion at the identity, induces a diffeomorphism `G ⧸ N ≃ G'` from the quotient Lie group by its
kernel `N`, sending the class of `g` to `φ g`. Its underlying map is the descended homomorphism
`Subgroup.quotientLiftSmoothHom`. -/
def quotientKerDiffeomorph [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N)
    (hsurj : Surjective φ) (hlie : Surjective (lieMap φ)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    (G ⧸ N) ≃ₘ⟮𝓘(ℝ, QuotientModelSpace I N), I'⟯ G' :=
  letI := quotientChartedSpaceOfIsClosed I hN
  haveI := lieGroup_quotientOfIsClosed (I := I) hN
  IsLocalDiffeomorph.diffeomorphOfBijective
    ((quotientLiftSmoothHom hN φ hφ.ge).isLocalDiffeomorph_of_lieMap_bijective
      ⟨injective_lieMap_quotientLiftSmoothHom hN φ hφ, fun X ↦ by
        obtain ⟨D, rfl⟩ := hlie X
        exact ⟨lieMap (quotientMkSmoothHom I hN) D,
          lieMap_quotientLiftSmoothHom_lieMap_quotientMkSmoothHom hN φ hφ.ge D⟩⟩)
    ⟨injective_quotientLiftSmoothHom hN φ hφ, fun y ↦ let ⟨g, hg⟩ := hsurj y; ⟨(g : G ⧸ N), hg⟩⟩

/-- The first isomorphism theorem for Lie groups sends the class of `g` to `φ g`. -/
@[simp]
theorem quotientKerDiffeomorph_mk [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N)
    (hsurj : Surjective φ) (hlie : Surjective (lieMap φ)) (g : G) :
    letI := quotientChartedSpaceOfIsClosed I hN
    quotientKerDiffeomorph I hN φ hφ hsurj hlie (g : G ⧸ N) = φ g := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  exact (congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) (g : G ⧸ N)).trans
    (quotientLiftSmoothHom_mk hN φ hφ.ge g)

/-- The inverse of the first isomorphism theorem for Lie groups sends `φ g` to the class of `g`. -/
@[simp]
theorem quotientKerDiffeomorph_symm_apply [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N)
    (hsurj : Surjective φ) (hlie : Surjective (lieMap φ)) (g : G) :
    letI := quotientChartedSpaceOfIsClosed I hN
    (quotientKerDiffeomorph I hN φ hφ hsurj hlie).symm (φ g) = (g : G ⧸ N) := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  rw [← quotientKerDiffeomorph_mk hN φ hφ hsurj hlie, Diffeomorph.symm_apply_apply]

/-- **Dimensions in the first isomorphism theorem.** If `N` is the kernel of a surjective smooth
homomorphism `φ : G → G'` with surjective Lie map, then `dim G' + dim N = dim G`. -/
theorem finrank_add_finrank_lieSubalgebraOfSubgroup_of_ker_eq [N.Normal]
    (hN : IsClosed (N : Set G)) (φ : ContMDiffMonoidMorphism I I' ∞ G G')
    (hφ : φ.toMonoidHom.ker = N) (hsurj : Surjective φ) (hlie : Surjective (lieMap φ)) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    Module.finrank ℝ E' + Module.finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule =
      Module.finrank ℝ E := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := quotientChartedSpaceOfIsClosed I hN
  -- `G ⧸ N` is diffeomorphic to `G'`, so their models, the tangent spaces, have the same
  -- dimension.
  have h : Module.finrank ℝ (QuotientModelSpace I N) = Module.finrank ℝ E' :=
    ((quotientKerDiffeomorph I hN φ hφ hsurj hlie).mfderivToContinuousLinearEquiv
    (by simp) 1).toLinearEquiv.finrank_eq
  rw [← h]
  exact finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I N hN

/-- **The vertical directions of a homomorphism are the directions of its kernel.** If `N` is the
kernel of a surjective smooth homomorphism `φ : G → G'` with surjective Lie map, then at every `g`
the kernel of `dφ_g` is the tangent space `𝔫 · g` of the orbit `N g` of left multiplication, for
the closed-subgroup Lie group structure of `N`. -/
theorem ker_mfderiv_eq_orbitTangent_of_ker_eq [N.Normal] (hN : IsClosed (N : Set G))
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N)
    (hsurj : Surjective φ) (hlie : Surjective (lieMap φ)) (g : G) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul (I'' := I)
      (M := G)
    (mfderiv I I' φ g).ker = (InfinitesimalAction.fundamental
      𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) N I G).orbitTangent g := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I) (M := G)
  -- Left multiplication by `N` is free, and `φ` is constant on its orbits.
  have hstab : MulAction.stabilizer N g = ⊥ := eq_bot_iff.2 fun k hk ↦ by
    rw [MulAction.mem_stabilizer_iff, smul_def, smul_eq_mul, mul_eq_right] at hk
    exact mem_bot.2 (OneMemClass.coe_eq_one.1 hk)
  refine ker_mfderiv_eq_orbitTangent_fundamental (Lie.isotropy_eq_bot_of_stabilizer_eq_bot hstab)
    (Filter.Eventually.of_forall fun k ↦ ?_) (φ.surjective_mfderiv_of_surjective_lieMap hlie g)
    (finrank_add_finrank_lieSubalgebraOfSubgroup_of_ker_eq hN φ hφ hsurj hlie)
  have hk : φ k = 1 := MonoidHom.mem_ker.1 (hφ ▸ k.property)
  rw [smul_def, smul_eq_mul, map_mul, hk, one_mul]

end FirstIsomorphism

/-! ### The exact sequence of tangent Lie algebras -/

section TangentLieAlgebra

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **The differential at the identity of the projection onto `G ⧸ N` is surjective**, as a map
`dπ : 𝔤 → Lie(G ⧸ N)` of tangent Lie algebras. -/
theorem surjective_groupLieAlgebraMap_mk' [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    Surjective ((QuotientGroup.mk' N).groupLieAlgebraMap I 𝓘(ℝ, QuotientModelSpace I N)) := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  intro v
  obtain ⟨w, hw⟩ := (isSubmersion_quotientMk (I := I) hN).surjective_mfderiv (by simp) 1 v
  exact ⟨w, by rw [MonoidHom.groupLieAlgebraMap_apply, QuotientGroup.coe_mk', hw]⟩

/-- **The kernel of `dπ : 𝔤 → Lie(G ⧸ N)` is the image of `dι : Lie(N) → 𝔤`**, for the projection
`π` onto `G ⧸ N` and the inclusion `ι` of `N` with any embedded-Lie-subgroup structure `d`, such as
the closed-subgroup structure `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`. With the
injectivity of `dι` (`TauCeti.Lie.EmbeddedLieSubgroupData.injective_mfderiv_subtypeVal`) and the
surjectivity of `dπ` (`Subgroup.surjective_groupLieAlgebraMap_mk'`), this is the short exact
sequence `0 → 𝔫 → 𝔤 → Lie(G ⧸ N) → 0` of tangent Lie algebras. -/
theorem ker_groupLieAlgebraMap_mk' [N.Normal] (hN : IsClosed (N : Set G))
    (d : Lie.EmbeddedLieSubgroupData I N E') :
    letI := quotientChartedSpaceOfIsClosed I hN
    letI := d.chartedSpace
    LinearMap.ker ((QuotientGroup.mk' N).groupLieAlgebraMap I
        𝓘(ℝ, QuotientModelSpace I N)).toLinearMap =
      LinearMap.range (N.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).toLinearMap := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  have := lieGroup_quotientOfIsClosed (I := I) hN
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := d.chartedSpace
  let _ := d.lieGroup
  have := d.finiteDimensional
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  let e' := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, QuotientModelSpace I N)) (n := ∞) (by simp)
      (1 : G ⧸ N))
  -- Read at the identity, the Lie map of `π` is the differential `dπ`.
  have hπ (D : LeftInvariantDerivation I G) :
      e'.symm ((QuotientGroup.mk' N).groupLieAlgebraMap I 𝓘(ℝ, QuotientModelSpace I N) (e D)) =
        lieMap (quotientMkSmoothHom I hN) D := by
    rw [← toMonoidHom_quotientMkSmoothHom (I := I) hN]
    exact leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap _ D
  have hrange := d.range_groupLieAlgebraMap_subtype
  dsimp only at hrange
  ext ξ
  obtain ⟨D, rfl⟩ : ∃ D, e D = ξ := e.surjective ξ
  -- Both sides say that `D` lies in the Lie algebra of `N`, whose image under `e` is that of `dι`.
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← map_eq_zero_iff e'.symm e'.symm.injective, hπ, lieMap_quotientMkSmoothHom_eq_zero_iff hN,
    hrange, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
  exact ⟨fun hD ↦ ⟨D, hD, rfl⟩, fun ⟨_, hD, h⟩ ↦ e.injective h ▸ hD⟩

/-- **The kernel of `dφ` is the image of `dι` for the kernel of `φ`.** If `N` is the kernel of a
surjective smooth homomorphism `φ : G → G'` of finite-dimensional Lie groups with surjective Lie
map, then the kernel of the differential `dφ : 𝔤 → Lie(G')` at the identity is the image of the
differential `dι : Lie(N) → 𝔤` of the inclusion of `N`, for any embedded-Lie-subgroup structure
`d` on `N`. Indeed `φ` factors as the projection `π` onto `G ⧸ N` followed by the diffeomorphism
`G ⧸ N ≃ G'` of the first isomorphism theorem (`Subgroup.quotientKerDiffeomorph`), so
`ker dφ = ker dπ`, which is the image of `dι` (`Subgroup.ker_groupLieAlgebraMap_mk'`). -/
theorem ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype [N.Normal]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N)
    (hsurj : Surjective φ) (hlie : Surjective (lieMap φ)) (d : Lie.EmbeddedLieSubgroupData I N E') :
    letI := d.chartedSpace
    LinearMap.ker (φ.toMonoidHom.groupLieAlgebraMap I I').toLinearMap =
      LinearMap.range (N.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).toLinearMap := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hN := d.isClosed
  let _ := quotientChartedSpaceOfIsClosed I hN
  have := lieGroup_quotientOfIsClosed (I := I) hN
  let Ψ := quotientKerDiffeomorph I hN φ hφ hsurj hlie
  let ψ := quotientLiftSmoothHom hN φ hφ.ge
  -- The descended homomorphism `ψ` is the diffeomorphism `Ψ`, and `φ = ψ ∘ π`.
  have hψ : (ψ.toMonoidHom : G ⧸ N → G') = Ψ := funext fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g => exact (quotientKerDiffeomorph_mk hN φ hφ hsurj hlie g).symm
  have hcomp : φ.toMonoidHom = ψ.toMonoidHom.comp (QuotientGroup.mk' N) :=
    MonoidHom.ext fun g ↦ (quotientLiftSmoothHom_mk hN φ hφ.ge g).symm
  rw [← ker_groupLieAlgebraMap_mk' hN d, hcomp,
    MonoidHom.groupLieAlgebraMap_comp _ _ (ψ.contMDiff_toFun.mdifferentiableAt (by simp))
      ((isSubmersion_quotientMk (I := I) hN).contMDiff.mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.ker_comp_of_ker_eq_bot]
  -- `dψ = dΨ` is injective.
  refine LinearMap.ker_eq_bot.2 fun a b hab ↦ ?_
  rw [ContinuousLinearMap.coe_coe, MonoidHom.groupLieAlgebraMap_apply,
    MonoidHom.groupLieAlgebraMap_apply, hψ, ← Ψ.mfderivToContinuousLinearEquiv_coe (by simp),
    ContinuousLinearEquiv.coe_coe] at hab
  exact (Ψ.mfderivToContinuousLinearEquiv (by simp) 1).injective hab

/-- **Dimensions of the kernel of a submersive homomorphism.** If `N` is the kernel of a surjective
smooth homomorphism `φ : G → G'` of finite-dimensional Lie groups with surjective differential
`dφ : 𝔤 → Lie(G')` at the identity, then `dim G' + dim N = dim G`, where `G'` and `N` have models
`F` and `E'`, for any embedded-Lie-subgroup structure `d` on `N`. This is rank-nullity for `dφ`, as
`ker dφ` is the image of the injective differential `dι` of the inclusion of `N`
(`Subgroup.ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype`). -/
theorem finrank_add_finrank_of_ker_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N)
    (hsurj : Surjective φ) (hdφ : Surjective (φ.toMonoidHom.groupLieAlgebraMap I I'))
    (d : Lie.EmbeddedLieSubgroupData I N E') :
    Module.finrank ℝ F + Module.finrank ℝ E' = Module.finrank ℝ E := by
  subst hφ
  -- `F`, the tangent space of `G'` at the identity, is the image of `𝔤` under `dφ`.
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (φ.toMonoidHom.groupLieAlgebraMap I I').toLinearMap hdφ
  let _ := d.chartedSpace
  have h := (φ.toMonoidHom.groupLieAlgebraMap I I').toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hdφ, finrank_top,
    ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype φ rfl hsurj
      (φ.surjective_lieMap_of_surjective_groupLieAlgebraMap hdφ) d,
    LinearMap.finrank_range_of_inj d.injective_groupLieAlgebraMap_subtype] at h
  -- The tangent Lie algebras are the model spaces by definition.
  exact h

/-- **A normal subgroup acts trivially on `𝔤 ⧸ 𝔫`.** For `n ∈ N` and `ξ ∈ 𝔤`, the difference
`Ad_n ξ - ξ` lies in the image `𝔫` of the differential `dι` of the inclusion of `N`, for any
embedded-Lie-subgroup structure on `N`. Indeed `dπ (Ad_n ξ) = Ad_{π n} (dπ ξ) = dπ ξ` for the
projection `π` onto `G ⧸ N`, as `π n = 1`, and the kernel of `dπ` is the image of `dι`
(`Subgroup.ker_groupLieAlgebraMap_mk'`). -/
theorem adjointContinuousLinearMap_sub_self_mem_range_groupLieAlgebraMap_subtype [N.Normal]
    (d : Lie.EmbeddedLieSubgroupData I N E') {n : G} (hn : n ∈ N) (ξ : GroupLieAlgebra I G) :
    letI := d.chartedSpace
    Lie.adjointContinuousLinearMap (I := I) n ξ - ξ ∈
      LinearMap.range (N.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).toLinearMap := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hN := d.isClosed
  let _ := quotientChartedSpaceOfIsClosed I hN
  have := lieGroup_quotientOfIsClosed (I := I) hN
  rw [← ker_groupLieAlgebraMap_mk' hN d, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap]
  simp [(QuotientGroup.eq_one_iff n).2 hn]

/-- **The orbit directions of the kernel of a submersive homomorphism.** Let `N` be the kernel of a
surjective smooth homomorphism `φ : G → G'` of finite-dimensional Lie groups with surjective Lie
map, with any embedded-Lie-subgroup structure `d`, and let `G` act smoothly on `M`. At every point
`x`, the orbit directions of `N` are the values `ξ_M(x)` of the fundamental vector fields of the
`ξ ∈ ker dφ`, because `ker dφ` is the image of `dι : Lie(N) → 𝔤`
(`Subgroup.ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype`). -/
theorem orbitTangent_fundamental_eq_map_ker_groupLieAlgebraMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hφ : φ.toMonoidHom.ker = N)
    (hsurj : Surjective φ) (hlie : Surjective (lieMap φ)) (d : Lie.EmbeddedLieSubgroupData I N E')
    (x : M) :
    letI := d.chartedSpace
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (I'' := IM) (M := M)
    (InfinitesimalAction.fundamental 𝓘(ℝ, E') N IM M).orbitTangent x =
      (LinearMap.ker (φ.toMonoidHom.groupLieAlgebraMap I I').toLinearMap).map
        ((InfinitesimalAction.fundamental I G IM M).eval x) := by
  let _ := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IM) (M := M)
  have hsmul := N.subtype.fundamentalVectorField_groupLieAlgebraMap (I := I) (I' := IM)
    (M := M) (J := 𝓘(ℝ, E')) (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) fun _ _ ↦ rfl
  subst hφ
  rw [ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype φ rfl hsurj hlie d]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_range, exists_exists_eq_and,
    InfinitesimalAction.mem_orbitTangent_iff, InfinitesimalAction.eval_apply,
    InfinitesimalAction.fundamental_apply, ContinuousLinearMap.coe_coe, hsmul]

end TangentLieAlgebra

/-! ### The residual action on an orbit space -/

section Action

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul N M] [IsCancelSMul N M]

/-- **The residual action is smooth.** If `G` acts smoothly on `M` and the closed normal subgroup
`N` acts freely and properly, then the quotient Lie group `G ⧸ N` acts smoothly on the orbit
manifold `M ⧸ N`, by `[g] • [x] = [g • x]`. -/
theorem contMDiffSMul_orbitRelQuotientOfIsClosed [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hN
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hN
    ContMDiffSMul 𝓘(ℝ, QuotientModelSpace I N)
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule E')
      ∞ (G ⧸ N) (MulAction.orbitRel.Quotient N M) := by
  let _ := quotientChartedSpaceOfIsClosed I hN
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hN
  have := isManifold_quotientOfIsClosed (I := I) hN
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hN
  have hπ := isSubmersion_quotientMk (I := I) hN
  have hπM := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hN
  refine ⟨((hπ.prodMap hπM).contMDiff_comp_iff
    (QuotientGroup.mk_surjective.prodMap Quotient.mk_surjective) le_rfl).1 ?_⟩
  -- On representatives the residual action is the action of `G` on `M`.
  have hcomp : (fun p : (G ⧸ N) × MulAction.orbitRel.Quotient N M ↦ p.1 • p.2) ∘
      Prod.map (QuotientGroup.mk : G → G ⧸ N) (Quotient.mk (MulAction.orbitRel N M)) =
        Quotient.mk (MulAction.orbitRel N M) ∘ fun p : G × M ↦ p.1 • p.2 :=
    funext fun p ↦ MulAction.orbitRel.Quotient.mk_smul_mk N p.1 p.2
  rw [hcomp]
  exact hπM.contMDiff.comp contMDiff_smul

end Action

end Subgroup

/-! ### The faithful quotient of an action -/

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-- **The faithful quotient of a smooth action acts smoothly.** If the Lie group `G` acts smoothly
on `M` and the kernel `K` of the action is closed, the quotient Lie group `G ⧸ K` acts smoothly on
`M` by `[g] • x = g • x`, and faithfully (`TauCeti.instFaithfulSMulQuotientKerToPermHom`). The
kernel is closed as soon as `M` is Hausdorff (`TauCeti.isClosed_ker_toPermHom`). -/
theorem contMDiffSMul_quotientKerToPermHom
    (hK : IsClosed ((MulAction.toPermHom G M).ker : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G M).ker) I' ∞
      (G ⧸ (MulAction.toPermHom G M).ker) M := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  refine ⟨fun p ↦ ?_⟩
  -- Near `p`, a smooth local section `s` of `G → G ⧸ K` writes the action as `(q, x) ↦ s q • x`.
  obtain ⟨U, hU, hpU, s, hs, hmks⟩ := (Subgroup.isSubmersion_quotientMk (I := I) hK)
    |>.exists_contMDiffOn_section_of_surjective QuotientGroup.mk_surjective p.1
  have hEq : (fun q : (G ⧸ (MulAction.toPermHom G M).ker) × M ↦ s q.1 • q.2) =ᶠ[nhds p]
      fun q ↦ q.1 • q.2 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq
    rw [← quotientKerToPermHom_mk_smul, hmks q.1 hq]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hEq.symm
  exact contMDiff_smul.contMDiffAt.comp p
    (((hs.contMDiffAt (hU.mem_nhds hpU)).comp p contMDiffAt_fst).prodMk contMDiffAt_snd)

/-- **The orbit directions of an action and of its faithful quotient agree.** For a closed kernel
`K`, the fundamental vector field of `ξ ∈ Lie(G)` is that of its image in `Lie(G ⧸ K)`, and every
element of `Lie(G ⧸ K)` is such an image, so `G` and `G ⧸ K` have the same orbit tangent space
at every point. -/
theorem orbitTangent_fundamental_quotientKerToPermHom [CompleteSpace E'] [IsManifold I' ∞ M]
    (hK : IsClosed ((MulAction.toPermHom G M).ker : Set G)) (x : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
    haveI := contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') hK
    (InfinitesimalAction.fundamental
        𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G M).ker)
        (G ⧸ (MulAction.toPermHom G M).ker) I' M).orbitTangent x =
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have := contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') hK
  have : ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G M).ker) I' 1
      (G ⧸ (MulAction.toPermHom G M).ker) M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  set φ := QuotientGroup.mk' (MulAction.toPermHom G M).ker
  -- The fundamental vector field of `ξ` is that of `dφ ξ`, since `g` acts as its coset `φ g`.
  have hX : ∀ ξ : GroupLieAlgebra I G,
      fundamentalVectorField I' (φ.groupLieAlgebraMap I
          𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G M).ker) ξ) x =
        fundamentalVectorField I' ξ x := fun ξ ↦
    congrFun (φ.fundamentalVectorField_groupLieAlgebraMap
      ((Subgroup.isSubmersion_quotientMk (I := I) hK).contMDiff.mdifferentiableAt (by simp))
      (fun g y ↦ (quotientKerToPermHom_mk_smul G M g y).symm) ξ) x
  ext v
  simp only [InfinitesimalAction.mem_orbitTangent_iff, InfinitesimalAction.fundamental_apply]
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun ⟨ξ, hξ⟩ ↦ ⟨_, (hX ξ).trans hξ⟩⟩
  obtain ⟨ξ, rfl⟩ := Subgroup.surjective_groupLieAlgebraMap_mk' (I := I) hK η
  exact ⟨ξ, (hX ξ).symm.trans hη⟩

end TauCeti
