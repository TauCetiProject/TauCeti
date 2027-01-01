/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.SchemePoints
public import TauCeti.AlgebraicGeometry.GroupScheme.Translation
import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Points
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The Weyl translates of the open cell cover the group scheme of a toral extension

Let `G` be the group scheme over `ℤ` of a toral extension `E` of a Chevalley datum `D`, with torus
`T`, and let `Ω ⊆ G` be its open cell: the image of the open immersion `U⁻ × T × U → G`
(`ToralExtension.isOpenImmersion_bigCellι`). For an integral point `n` of `G`, the translate `n Ω`
is the image of the open immersion of `Ω` followed by left translation by `n`. This file proves that
the translates `n_w Ω` form an open cover of the scheme `G`, for any choice of representatives `n_w`
of the elements of the Weyl group in the Weyl subgroup `D.weylSubgroup ℤ` of `D`, mapped into `G` by
`E.pointsInclusion ℤ`. Since `Ω` is smooth over `ℤ`, of relative dimension the rank of `T` plus the
number of roots, so is `G`.

A morphism `Spec A ⟶ G` over `ℤ` with point `g` factors through `n Ω` exactly when `n⁻¹ g` is a
product of points of `U⁻`, `T` and `U` over `A`
(`ToralExtension.exists_comp_bigCellι_leftTranslation_eq_iff`). For a local ring `A` some `n_w` has
this property by `ToralExtension.exists_inv_mul_mem_range_bigCellMul`, and the residue fields of `G`
give the cover. For the group scheme of `D` itself this is `ChevalleyDatum.bigCellOpenCover`.

## Main definitions

* `ToralExtension.bigCellOpenCover`: the open cover of the group scheme by the translates of the
  open cell by representatives of the Weyl group in the Weyl subgroup of `D`.

## Main results

* `ToralExtension.exists_comp_bigCellι_leftTranslation_eq_iff`: the points of a translate over every
  commutative ring.
* `ToralExtension.exists_comp_bigCellι_leftTranslation_eq_of_isLocalRing`: a point over a local ring
  lies in one translate.
* `ToralExtension.exists_mem_range_bigCellι_leftTranslation`: the translates cover the group scheme.
* `ToralExtension.smoothOfRelativeDimension_groupScheme_X_hom`: the group scheme is smooth over `ℤ`,
  of relative dimension the rank of the torus plus the number of roots; in particular it is smooth
  (`ToralExtension.smooth_groupScheme_X_hom`), and so is its coordinate algebra
  (`ToralExtension.smooth_coordinateHopfAlgebra`).

## References

* B. Conrad, *Reductive group schemes*, Corollary 1.4.14 and Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv
open TauCeti.AlgebraicGeometry TauCeti.UniversalEnvelopingAlgebra
open scoped CategoryTheory.MonObj

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

noncomputable section

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {κ : Type} [Fintype κ]
variable (E : D.ToralExtension κ)

variable {A : Type} [CommRing A]

/-- On scheme-valued points, `U⁻ × T × U → G` sends a point `F` of `U⁻ × T × U` to the
specialization of the generic point of the big cell along `F`. -/
theorem specMap_comp_bigCellι (F : t.BigCellCoordinateRing κ →+* A) :
    Spec.map (CommRingCat.ofHom F) ≫ E.bigCellι =
      ((E.schemePointsMulEquiv A).symm
        ((E.pointsPresentation _).map (E.pointsPresentation A) F E.genericBigCellPoint)).left := by
  rw [schemePointsMulEquiv_symm_apply_left,
    GeneralLinear.IntegralPointsPresentation.evalRingHom_map, evalRingHom_genericBigCellPoint,
    bigCellι_def, AlgHom.toRingHom_eq_coe, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

/-- A morphism from an affine scheme to the group scheme factors through the open cell exactly when
its point is a product of points of `U⁻`, `T` and `U`. -/
theorem exists_comp_bigCellι_eq_iff
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) :
    (∃ q : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (t.BigCellCoordinateRing κ)),
      q ≫ E.bigCellι = p.left) ↔ E.schemePointsMulEquiv A p ∈ Set.range (E.bigCellMul A) := by
  obtain ⟨g, rfl⟩ := (E.schemePointsMulEquiv A).symm.surjective p
  rw [MulEquiv.apply_symm_apply]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨F, rfl⟩ := Spec.map_surjective q
    rw [← CommRingCat.ofHom_hom F, specMap_comp_bigCellι] at hq
    rw [← (E.schemePointsMulEquiv A).symm.injective (Over.OverMorphism.ext hq)]
    exact E.map_genericBigCellPoint_mem_range_bigCellMul _
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := E.exists_map_genericBigCellPoint_eq_bigCellMul x
    exact ⟨_, by rw [specMap_comp_bigCellι, ha]⟩

/-- A morphism from an affine scheme to the group scheme, with point `g`, factors through the
translate of the open cell by `n` exactly when `n⁻¹ g` is a product of points of `U⁻`, `T` and
`U`. -/
theorem exists_comp_bigCellι_leftTranslation_eq_iff (n : E.points ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) :
    (∃ q : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (t.BigCellCoordinateRing κ)),
      q ≫ E.bigCellι ≫ (leftTranslation (E.integralSection n)).hom.left = p.left) ↔
      ((E.pointsPresentation ℤ).map (E.pointsPresentation A) (Int.castRingHom A) n)⁻¹ *
        E.schemePointsMulEquiv A p ∈ Set.range (E.bigCellMul A) := by
  refine (exists_comp_leftTranslation_hom_left_eq_iff _ _ p).trans ?_
  refine (E.exists_comp_bigCellι_eq_iff _).trans ?_
  rw [map_mul, map_inv, toUnit_comp_integralSection, MulEquiv.apply_symm_apply]

variable (rep : (t.simplyConnectedRootDatum ht).weylGroup → D.weylSubgroup ℤ)
  (hrep : ∀ w, D.weylSubgroupQuotientMulEquiv ℤ (QuotientGroup.mk (rep w)) = w)

include hrep in
/-- **A point over a local ring lies in one of the translates `n_w Ω`**, for any choice of
representatives of the elements of the Weyl group in `D.weylSubgroup ℤ`, with images `n_w` in the
integral points of the toral extension. -/
theorem exists_comp_bigCellι_leftTranslation_eq_of_isLocalRing [IsLocalRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) :
    ∃ (w : (t.simplyConnectedRootDatum ht).weylGroup)
      (q : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (t.BigCellCoordinateRing κ))),
      q ≫ E.bigCellι ≫
        (leftTranslation (E.integralSection (E.pointsInclusion ℤ (rep w)))).hom.left = p.left := by
  obtain ⟨w, hw⟩ := E.exists_inv_mul_mem_range_bigCellMul A
    (fun w => D.weylSubgroupMap ℤ (Int.castRingHom A) (rep w))
    (fun w => by rw [weylSubgroupQuotientMulEquiv_mk_weylSubgroupMap, hrep])
    (E.schemePointsMulEquiv A p)
  refine ⟨w, (E.exists_comp_bigCellι_leftTranslation_eq_iff _ p).mpr ?_⟩
  rwa [E.map_pointsInclusion (Int.castRingHom A), ← coe_weylSubgroupMap]

include hrep in
/-- **The translates `n_w Ω` cover the group scheme**, for any choice of representatives of the
elements of the Weyl group in `D.weylSubgroup ℤ`, with images `n_w` in the integral points of the
toral extension. -/
theorem exists_mem_range_bigCellι_leftTranslation (x : E.groupScheme.X.left) :
    ∃ w, x ∈ Set.range
      (E.bigCellι ≫ (leftTranslation (E.integralSection (E.pointsInclusion ℤ (rep w)))).hom.left) :=
  Scheme.exists_mem_range_of_forall_field _ (fun _ _ p =>
    E.exists_comp_bigCellι_leftTranslation_eq_of_isLocalRing rep hrep
      (Over.homMk p (specZIsTerminal.hom_ext _ _))) x

/-- **The open cover of the group scheme of a toral extension by the Weyl translates of the open
cell**, for a choice of representatives of the elements of the Weyl group in `D.weylSubgroup ℤ`,
mapped into the integral points of the toral extension. -/
abbrev bigCellOpenCover : E.groupScheme.X.left.OpenCover :=
  leftTranslationOpenCover E.bigCellι (fun w => E.integralSection (E.pointsInclusion ℤ (rep w)))
    (E.exists_mem_range_bigCellι_leftTranslation rep hrep)

/-- **The group scheme of a toral extension is smooth over `ℤ`**, of relative dimension the rank of
the torus plus the number of roots. -/
instance smoothOfRelativeDimension_groupScheme_X_hom :
    SmoothOfRelativeDimension (Fintype.card κ + t.numRoots) E.groupScheme.X.hom := by
  refine property_hom_of_forall_exists_mem_range_leftTranslation (P := @SmoothOfRelativeDimension _)
    _ _ (E.exists_mem_range_bigCellι_leftTranslation _
      (D.weylSubgroupQuotientMulEquiv_mk_out_weylQuotientLift ℤ)) ?_
  infer_instance

omit [Fintype κ] in
/-- The group scheme of a toral extension is smooth over `ℤ`. -/
instance smooth_groupScheme_X_hom [Finite κ] : Smooth E.groupScheme.X.hom :=
  have := Fintype.ofFinite κ
  SmoothOfRelativeDimension.smooth (Fintype.card κ + t.numRoots) _

omit [Fintype κ] in
/-- The coordinate algebra of the group scheme of a toral extension is smooth over `ℤ`. -/
instance smooth_coordinateHopfAlgebra [Finite κ] : Algebra.Smooth ℤ E.coordinateHopfAlgebra :=
  (smoothCommHopfAlgProperty_iff _).mp <| (algebraSmooth_iff_smooth_hopfSpec ℤ _).mpr <|
    (smoothAffineGroupSchemeProperty_iff _ _).mpr E.smooth_groupScheme_X_hom

end

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension
