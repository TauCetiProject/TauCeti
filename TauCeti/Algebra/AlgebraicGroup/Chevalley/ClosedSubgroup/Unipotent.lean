/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Product.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Subsystem
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# The unipotent closed subgroup schemes of a Chevalley group

Let `G_D` be the group scheme over `ℤ` of a Chevalley datum `D`, and let `degree` be a rational
degree on integral weights, that is, an additive map `ℤ^r → ℚ`. The root subgroups of the roots of
positive degree generate a unipotent subgroup `U_degree(A)` of `G_D(A)` for every commutative ring
`A`. For the height this is the subgroup `U⁺(A)` of the positive roots, and for its negative the
subgroup `U⁻(A)` of the negative roots.

This file proves that `U_degree` is a closed subgroup scheme of `G_D`, cut out by the Hopf ideal
`ChevalleyDatum.unipotentIdeal`, and that **it does not depend on an order of the roots**. For any
enumeration `γ₁, …, γₙ` of the roots of positive degree, multiplication

```text
𝔾ₐⁿ → G_D,   (u₁, …, uₙ) ↦ x_{γ₁}(u₁) ⋯ x_{γₙ}(uₙ)
```

is an isomorphism onto this one subgroup scheme. In particular its coordinate ring is a polynomial
ring over `ℤ`, so it is smooth over `ℤ` of relative dimension the number of roots of positive
degree.

The pullback of functions along the ordered product is surjective, by integral recovery of the root
coordinates. Over every ring the ordered products form the group `U_degree(A)`, by the commutator
relations. So the kernel of the pullback is a Hopf ideal, and it is determined by the points
`U_degree(A)`, in which the order does not occur.

## Main declarations

* `TauCeti.DynkinType.ChevalleyDatum.rootProductPullback`: pullback of functions on `G_D` along an
  ordered product of root subgroups.
* `TauCeti.DynkinType.ChevalleyDatum.unipotentIdeal`: the Hopf ideal of `U_degree`.
* `TauCeti.DynkinType.ChevalleyDatum.mem_quotientPointsSubgroup_unipotentIdeal_iff`: the points of
  `U_degree` over every commutative ring, with the special cases `U⁺` and `U⁻`.
* `TauCeti.DynkinType.ChevalleyDatum.ker_rootProductPullback`: the kernel of the pullback along the
  ordered product is `unipotentIdeal`, for every order.
* `TauCeti.DynkinType.ChevalleyDatum.unipotentCoordinateEquiv`: the coordinate ring of `U_degree` is
  a polynomial ring, for every order.
* `TauCeti.DynkinType.ChevalleyDatum.rootProductIso`: the ordered product is an isomorphism of
  schemes onto `U_degree`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 17.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.7.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

-- Use the `ℤ`-module structures underlying the algebra structures of the coordinate rings.
attribute [local instance high] Algebra.toModule Algebra.toSMul

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### Pullback along an ordered product -/

/-- The pullback of functions on `G_D` along the ordered product of the root subgroups of the list
`l`: evaluation at the product of the root elements with independent variables as parameters. -/
def rootProductPullback (l : List (Fin t.numRoots)) :
    D.coordinateHopfAlgebra →ₐ[ℤ] MvPolynomial {γ // γ ∈ l} ℤ :=
  ((D.pointsPresentation _).mulEquiv (A := CommAlgCat.of ℤ (MvPolynomial {γ // γ ∈ l} ℤ)).symm
    (l.map fun γ ↦ D.rootSubgroupPoints γ _
      (Multiplicative.ofAdd (t.universalRootParameter l γ))).prod).ofConv

/-- The specializations of the pullback along an ordered product are the ordered products with the
specialized parameters. -/
theorem mulEquiv_comp_rootProductPullback (l : List (Fin t.numRoots)) {A : Type*} [CommRing A]
    [Algebra ℤ A] (f : MvPolynomial {γ // γ ∈ l} ℤ →ₐ[ℤ] A) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
        (toConv (f.comp (D.rootProductPullback l))) =
      (l.map fun γ ↦ D.rootSubgroupPoints γ A
        (Multiplicative.ofAdd (f (t.universalRootParameter l γ)))).prod := by
  rw [mulEquiv_toConv_comp, rootProductPullback, toConv_ofConv, MulEquiv.apply_symm_apply,
    map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun γ _ ↦ D.map_rootSubgroupPoints _ γ _)

/-- The pullback along an ordered product sends the universal matrix of `G_D` to the matrix of the
universal ordered product. -/
@[simp↓]
theorem map_rootProductPullback_coordinateMatrix (l : List (Fin t.numRoots)) :
    D.coordinateMatrix.map (D.rootProductPullback l) = D.universalRootProduct l := by
  have h := D.mulEquiv_comp_rootProductPullback l (AlgHom.id ℤ _)
  rw [AlgHom.id_comp] at h
  rw [D.map_coordinateMatrix, h, universalRootProduct_def, Subgroup.val_list_prod,
    ← Units.coeHom_apply, map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def, Units.coeHom_apply, AlgHom.id_apply]

/-- The pullback along an ordered product of distinct roots of positive degree is surjective: the
root coordinates are functions on `G_D`. -/
theorem rootProductPullback_surjective {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (degree : (Fin t.rank → ℤ) →+ ℚ)
    (hdegree : ∀ γ ∈ l, 0 < degree ((t.simplyConnectedRootDatum ht).root γ)) :
    Function.Surjective (D.rootProductPullback l) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff,
    ← D.adjoin_universalRootProduct_eq_top hl degree hdegree, Algebra.adjoin_le_iff]
  rintro _ ⟨rs, rfl⟩
  exact ⟨D.coordinateMatrix rs.1 rs.2,
    congrFun (congrFun (D.map_rootProductPullback_coordinateMatrix l) rs.1) rs.2⟩

/-- For an enumeration `l` of the roots of positive degree, the specializations of the pullback
along the ordered product are the points generated by the root subgroups of these roots. -/
theorem exists_comp_rootProductPullback_eq_iff (degree : (Fin t.rank → ℤ) →+ ℚ)
    {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (hmem : ∀ γ, γ ∈ l ↔ 0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    {A : Type*} [CommRing A] [Algebra ℤ A] (g : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    (∃ f : MvPolynomial {γ // γ ∈ l} ℤ →ₐ[ℤ] A, f.comp (D.rootProductPullback l) = g.ofConv) ↔
      (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) g ∈
        D.subsystemPoints {γ | 0 < degree ((t.simplyConnectedRootDatum ht).root γ)} A := by
  rw [D.mem_subsystemPoints_iff_exists_list_prod_of_degree degree (fun _ ↦ Iff.rfl) hl hmem]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun γ ↦ f (t.universalRootParameter l γ), ?_⟩
    rw [← mulEquiv_comp_rootProductPullback, hf, toConv_ofConv]
  · rintro ⟨u, hu⟩
    refine ⟨MvPolynomial.aeval fun γ ↦ u γ, WithConv.toConv_injective ?_⟩
    apply ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).injective
    rw [mulEquiv_comp_rootProductPullback, toConv_ofConv, ← hu]
    refine congrArg List.prod (List.map_congr_left fun γ hγ ↦ ?_)
    rw [t.universalRootParameter_of_mem l hγ, MvPolynomial.aeval_X]

/-! ### The closed subgroup scheme -/

section Degree

variable (degree : (Fin t.rank → ℤ) →+ ℚ)

/-- **The unipotent closed subgroup scheme of a degree.** The Hopf ideal of the closed subgroup
scheme `U_degree` of `G_D` whose points over every commutative ring are generated by the root
subgroups of the roots of positive degree. For the height this is `U⁺`, and for its negative `U⁻`.
It is defined as the kernel of the pullback along one ordered product of these root subgroups;
by `ChevalleyDatum.ker_rootProductPullback` every order gives the same ideal. -/
def unipotentIdeal : HopfIdeal ℤ D.coordinateHopfAlgebra :=
  HopfIdeal.kerOfPointsSubgroup
    (D.rootProductPullback (Finset.univ.filter fun γ ↦
      0 < degree ((t.simplyConnectedRootDatum ht).root γ)).toList)
    (D.rootProductPullback_surjective (Finset.nodup_toList _) degree fun γ hγ ↦ by simpa using hγ)
    (fun A ↦ (D.subsystemPoints {γ | 0 < degree ((t.simplyConnectedRootDatum ht).root γ)} A).comap
      ((D.pointsPresentation A).mulEquiv).toMonoidHom)
    fun _ g ↦ Subgroup.mem_comap.trans
      (D.exists_comp_rootProductPullback_eq_iff degree (Finset.nodup_toList _)
        (fun γ ↦ by simp) g).symm

/-- **The points of the unipotent subgroup scheme.** Over every commutative ring, the points of
`U_degree` are the subgroup generated by the root subgroups of the roots of positive degree. -/
theorem mem_quotientPointsSubgroup_unipotentIdeal_iff {A : Type*} [CommRing A] [Algebra ℤ A]
    (g : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup D.coordinateHopfAlgebra (D.unipotentIdeal degree)
        (CommAlgCat.of ℤ A) ↔
      (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) g ∈
        D.subsystemPoints {γ | 0 < degree ((t.simplyConnectedRootDatum ht).root γ)} A := by
  rw [unipotentIdeal, HopfIdeal.mem_quotientPointsSubgroup_kerOfPointsSubgroup_iff]
  exact D.exists_comp_rootProductPullback_eq_iff degree (Finset.nodup_toList _)
    (fun γ ↦ by simp) g

/-- The points of the unipotent subgroup scheme of the height are the points `U⁺(A)` generated by
the positive root subgroups. -/
theorem mem_quotientPointsSubgroup_unipotentIdeal_weightDegree_iff {A : Type*} [CommRing A]
    [Algebra ℤ A] (g : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup D.coordinateHopfAlgebra
        (D.unipotentIdeal (t.weightDegree ht)) (CommAlgCat.of ℤ A) ↔
      (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) g ∈ D.positivePoints A := by
  rw [mem_quotientPointsSubgroup_unipotentIdeal_iff, positivePoints_def]
  simp only [t.weightDegree_root_pos_iff ht, Set.ofPred_mem_eq]

/-- The points of the unipotent subgroup scheme of the negative of the height are the points
`U⁻(A)` generated by the negative root subgroups. -/
theorem mem_quotientPointsSubgroup_unipotentIdeal_neg_weightDegree_iff {A : Type*} [CommRing A]
    [Algebra ℤ A] (g : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup D.coordinateHopfAlgebra
        (D.unipotentIdeal (-t.weightDegree ht)) (CommAlgCat.of ℤ A) ↔
      (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) g ∈ D.negativePoints A := by
  rw [mem_quotientPointsSubgroup_unipotentIdeal_iff, negativePoints_def]
  simp only [t.neg_weightDegree_root_pos_iff ht, Set.ofPred_mem_eq]

/-- The unipotent subgroup scheme depends only on the set of roots of positive degree: more such
roots give a larger subgroup scheme, hence a smaller Hopf ideal. -/
theorem unipotentIdeal_le_of_forall_pos_imp {degree degree' : (Fin t.rank → ℤ) →+ ℚ}
    (h : ∀ γ, 0 < degree' ((t.simplyConnectedRootDatum ht).root γ) →
      0 < degree ((t.simplyConnectedRootDatum ht).root γ)) :
    D.unipotentIdeal degree ≤ D.unipotentIdeal degree' :=
  (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le _ _).mpr fun A g hg ↦
    (D.mem_quotientPointsSubgroup_unipotentIdeal_iff degree g).mpr <|
      D.subsystemPoints_mono (fun γ ↦ h γ) A
        ((D.mem_quotientPointsSubgroup_unipotentIdeal_iff degree' g).mp hg)

variable {l : List (Fin t.numRoots)} (hl : l.Nodup)
  (hmem : ∀ γ, γ ∈ l ↔ 0 < degree ((t.simplyConnectedRootDatum ht).root γ))

include hl hmem in
/-- **Independence of the order of the roots.** For every enumeration `l` of the roots of positive
degree, the functions on `G_D` which vanish on the ordered product of the root subgroups along `l`
form the same ideal, namely the Hopf ideal of `U_degree`. -/
theorem ker_rootProductPullback :
    RingHom.ker (D.rootProductPullback l :
      D.coordinateHopfAlgebra →+* MvPolynomial {γ // γ ∈ l} ℤ) =
        (D.unipotentIdeal degree).toIdeal :=
  (HopfIdeal.toIdeal_eq_ker_of_forall_mem_iff _ _ fun _ g ↦
    (D.mem_quotientPointsSubgroup_unipotentIdeal_iff degree g).trans
      (D.exists_comp_rootProductPullback_eq_iff degree hl hmem g).symm).symm

/-- **The coordinate ring of the unipotent subgroup scheme is a polynomial ring over `ℤ`**, for
every enumeration `l` of the roots of positive degree: the variable of `γ` is the coordinate of the
factor `x_γ` in the ordered product along `l`. -/
def unipotentCoordinateEquiv :
    CommHopfAlgCat.quotient D.coordinateHopfAlgebra (D.unipotentIdeal degree) ≃ₐ[ℤ]
      MvPolynomial {γ // γ ∈ l} ℤ :=
  (Ideal.quotientEquivAlgOfEq ℤ (D.ker_rootProductPullback degree hl hmem).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (D.rootProductPullback_surjective hl degree fun γ hγ ↦ (hmem γ).mp hγ))

/-- The polynomial coordinates on `U_degree` are pullback along the ordered product. -/
@[simp]
theorem unipotentCoordinateEquiv_mk (x : D.coordinateHopfAlgebra) :
    D.unipotentCoordinateEquiv degree hl hmem (Ideal.Quotient.mk _ x) =
      D.rootProductPullback l x := by
  rw [unipotentCoordinateEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The pullback along an ordered product of functions on the ambient `GLₙ` is the restriction to
`G_D` followed by the pullback of functions on `G_D`. -/
theorem rootProductPullback_comp_mkₐ (l : List (Fin t.numRoots)) :
    (D.rootProductPullback l).comp (Ideal.Quotient.mkₐ ℤ _) = D.rootProductCoordinateMap l := by
  apply GeneralLinear.coordinateHopfAlgebra_algHom_ext
  intro i j
  rw [← GeneralLinear.genericMatrix_apply, rootProductCoordinateMap_genericMatrix,
    ← map_rootProductPullback_coordinateMatrix, coordinateMatrix_def, AlgHom.comp_apply,
    Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- The spectrum of the pullback of functions is the universal parameter point followed by ordered
multiplication. -/
theorem spec_map_rootProductPullback (l : List (Fin t.numRoots)) :
    Spec.map (CommRingCat.ofHom (D.rootProductPullback l).toRingHom) ≫
      eqToHom D.groupScheme_X_left.symm =
        (t.rootProductParametersPoint l ≫ D.rootProduct l).left := by
  have hι : eqToHom D.groupScheme_X_left.symm ≫ D.groupSchemeι.hom.hom.left =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ ℤ _).toRingHom) ≫
        eqToHom (GeneralLinear.groupScheme_X_left ℤ D.dim).symm := by
    rw [groupSchemeι_def, UniversalEnvelopingAlgebra.kostantToralGroupSchemeι_def,
      Grp.comp_hom_hom, Over.comp_left, DiagonalizableGroup.eqToHom_hom_hom_left,
      CommHopfAlgCat.quotientSpecι_hom_hom]
    -- `D.groupScheme` is by definition the spectrum of its coordinate ring.
    exact Category.id_comp _
  have hc : CommRingCat.ofHom (D.rootProductCoordinateMap l).toRingHom =
      CommRingCat.ofHom (Ideal.Quotient.mkₐ ℤ _).toRingHom ≫
        CommRingCat.ofHom (D.rootProductPullback l).toRingHom := by
    rw [← rootProductPullback_comp_mkₐ, ← CommRingCat.ofHom_comp]
    -- The ring homomorphism of a composite is the composite of the ring homomorphisms.
    rfl
  have h := D.spec_map_rootProductCoordinateMap l
  rw [← Category.assoc (t.rootProductParametersPoint l), hc, Spec.map_comp, Category.assoc,
    ← hι] at h
  exact (cancel_mono D.groupSchemeι.hom.hom.left).mp ((Category.assoc _ _ _).trans h)

/-- **Ordered multiplication is an isomorphism of schemes onto the unipotent subgroup scheme**, for
every enumeration `l` of the roots of positive degree. The target does not depend on `l`. -/
def rootProductIso : t.rootProductParameters l ≅
    (CommHopfAlgCat.quotientSpec D.coordinateHopfAlgebra (D.unipotentIdeal degree)).X :=
  (asIso (t.rootProductParametersPoint l)).symm ≪≫
    Over.isoMk (Scheme.Spec.mapIso
      (D.unipotentCoordinateEquiv degree hl hmem).toRingEquiv.toCommRingCatIso.op)
      (specZIsTerminal.hom_ext _ _)

/-- The isomorphism onto the unipotent subgroup scheme, followed by the inclusion into `G_D`, is
ordered multiplication of the root subgroups. -/
@[reassoc (attr := simp)]
theorem rootProductIso_hom_comp_quotientSpecι :
    (D.rootProductIso degree hl hmem).hom ≫
      (CommHopfAlgCat.quotientSpecι D.coordinateHopfAlgebra (D.unipotentIdeal degree)).hom.hom =
        D.rootProduct l := by
  rw [← cancel_epi (t.rootProductParametersPoint l), rootProductIso, Iso.trans_hom, Iso.symm_hom,
    asIso_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  apply Over.OverMorphism.ext
  rw [← spec_map_rootProductPullback, CommHopfAlgCat.quotientSpecι_hom_hom]
  have h : (D.rootProductPullback l).toRingHom =
      ((D.unipotentCoordinateEquiv degree hl hmem).toRingEquiv.toRingHom).comp
        (Ideal.Quotient.mkₐ ℤ (D.unipotentIdeal degree).toIdeal).toRingHom :=
    RingHom.ext fun x ↦ (D.unipotentCoordinateEquiv_mk degree hl hmem x).symm
  rw [h, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  -- `D.groupScheme` is by definition the spectrum of its coordinate ring.
  exact congrArg (Spec.map _ ≫ ·) (Category.comp_id _).symm

/-- **The unipotent subgroup scheme is smooth over `ℤ`**, of relative dimension the number of roots
of positive degree. -/
instance isStandardSmoothOfRelativeDimension_quotient_unipotentIdeal :
    Algebra.IsStandardSmoothOfRelativeDimension
      (Nat.card {γ // 0 < degree ((t.simplyConnectedRootDatum ht).root γ)}) ℤ
      (CommHopfAlgCat.quotient D.coordinateHopfAlgebra (D.unipotentIdeal degree)) := by
  let l := (Finset.univ.filter fun γ ↦
    0 < degree ((t.simplyConnectedRootDatum ht).root γ)).toList
  have hmem (γ) : γ ∈ l ↔ 0 < degree ((t.simplyConnectedRootDatum ht).root γ) := by simp [l]
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hmem)]
  have := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℤ {γ // γ ∈ l}
  exact .of_algEquiv (n := Nat.card {γ // γ ∈ l})
    (D.unipotentCoordinateEquiv degree (Finset.nodup_toList _) hmem).symm

end Degree

end

end TauCeti.DynkinType.ChevalleyDatum
