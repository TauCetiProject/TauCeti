/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Open
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Uniqueness
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SchemePoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Quotient
public import TauCeti.AlgebraicGeometry.GroupScheme.Translation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Smooth
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# The Weyl translates of the big cell cover a Chevalley group scheme

Let `G` be the group scheme over `ℤ` of a Chevalley datum `D`, and `Ω ⊆ G` its big cell: the open
subscheme where the leading weight-block minors are units, onto which multiplication
`U⁻ × T × U ⟶ Ω` is an isomorphism (`ChevalleyDatum.isIso_specMap_bigCellParametrization`). For an
integral point `n` of `G`, the translate `n Ω` is the image of the open immersion of `Ω` followed by
left translation by `n`. This file proves that the translates `n_w Ω` form an open cover of the
scheme `G`, for any choice of representatives `n_w` of the elements of the Weyl group in the Weyl
subgroup `D.weylSubgroup ℤ`. Since `Ω` is smooth over `ℤ` of relative dimension the rank plus the
number of roots, so is `G`.

A morphism `Spec A ⟶ G` over `ℤ` with point `g` factors through `n Ω` exactly when `n⁻¹ g` is a
product of points of `U⁻`, `T` and `U` over `A`
(`ChevalleyDatum.exists_comp_blockBigCellι_leftTranslation_eq_iff`). For a local ring `A` some `n_w`
has this property by `ChevalleyDatum.exists_inv_mul_mem_range_bigCellMul`, and the residue fields of
`G` give the cover. This is a cover of the scheme: over a general ring, a point need not lie in one
translate.

## Main definitions

* `ChevalleyDatum.bigCellOpenCover`: the open cover of the group scheme by the translates of the big
  cell by representatives of the Weyl group in `D.weylSubgroup ℤ`.

## Main results

* `ChevalleyDatum.exists_comp_blockBigCellι_leftTranslation_eq_iff`: the points of a translate over
  every commutative ring.
* `ChevalleyDatum.exists_comp_blockBigCellι_leftTranslation_eq_of_isLocalRing`: a point over a local
  ring lies in one translate.
* `ChevalleyDatum.exists_mem_range_blockBigCellι_leftTranslation`: the translates cover the group
  scheme.
* `ChevalleyDatum.smoothOfRelativeDimension_groupScheme_X_hom`: the group scheme is smooth over `ℤ`
  of relative dimension `t.rank + t.numRoots`; in particular it is smooth
  (`ChevalleyDatum.smooth_groupScheme_X_hom`), and so is its coordinate algebra
  (`ChevalleyDatum.smooth_coordinateHopfAlgebra`).

## References

* B. Conrad, *Reductive group schemes*, Corollary 1.4.14 and Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv
open TauCeti.AlgebraicGeometry TauCeti.UniversalEnvelopingAlgebra
open scoped CategoryTheory.MonObj

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

local notation "ρ" => orderedWeightBlockEquiv (t.weightDegree ht) D.weight

variable {A : Type} [CommRing A]

/-- A morphism from an affine scheme to the group scheme factors through the big cell exactly when
its point is a product of points of `U⁻`, `T` and `U`. -/
theorem exists_comp_blockBigCellι_eq_iff
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    (∃ q : Spec (CommRingCat.of A) ⟶ D.blockBigCell ρ, q ≫ D.blockBigCellι ρ = p.left) ↔
      D.schemePointsMulEquiv A p ∈ Set.range (D.bigCellMul A) := by
  obtain ⟨g, rfl⟩ := (D.schemePointsMulEquiv A).symm.surjective p
  rw [MulEquiv.apply_symm_apply, schemePointsMulEquiv_symm_apply_left, blockBigCellι_def,
    mem_range_bigCellMul_iff_isUnit_evalRingHom]
  constructor
  · rintro ⟨q, hq⟩
    have hq' : CommRingCat.ofHom (algebraMap D.coordinateHopfAlgebra
        (D.BlockBigCellCoordinateAlgebra ρ)) ≫ Spec.preimage q =
          CommRingCat.ofHom ((D.pointsPresentation A).evalRingHom g) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, ← cancel_mono (eqToHom D.groupScheme_X_left.symm),
        Category.assoc, hq]
    exact Localization.isUnit_of_comp_algebraMap _ (ψ := (Spec.preimage q).hom)
      (ConcreteCategory.congr_hom hq')
  · intro h
    refine ⟨Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift _ h)), ?_⟩
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      IsLocalization.Away.lift_comp]

/-- A morphism from an affine scheme to the group scheme, with point `g`, factors through the
translate of the big cell by `n` exactly when `n⁻¹ g` is a product of points of `U⁻`, `T` and
`U`. -/
theorem exists_comp_blockBigCellι_leftTranslation_eq_iff (n : D.points ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    (∃ q : Spec (CommRingCat.of A) ⟶ D.blockBigCell ρ,
      q ≫ D.blockBigCellι ρ ≫ (leftTranslation (D.integralSection n)).hom.left = p.left) ↔
      ((D.pointsPresentation ℤ).map (D.pointsPresentation A) (Int.castRingHom A) n)⁻¹ *
        D.schemePointsMulEquiv A p ∈ Set.range (D.bigCellMul A) := by
  refine (exists_comp_leftTranslation_hom_left_eq_iff _ _ p).trans ?_
  refine (D.exists_comp_blockBigCellι_eq_iff _).trans ?_
  rw [map_mul, map_inv, toUnit_comp_integralSection, MulEquiv.apply_symm_apply]

variable (rep : (t.simplyConnectedRootDatum ht).weylGroup → D.weylSubgroup ℤ)
  (hrep : ∀ w, D.weylSubgroupQuotientMulEquiv ℤ (QuotientGroup.mk (rep w)) = w)

include hrep in
/-- **A point over a local ring lies in one of the translates `n_w Ω`**, for any choice of
representatives `n_w` of the elements of the Weyl group in `D.weylSubgroup ℤ`. -/
theorem exists_comp_blockBigCellι_leftTranslation_eq_of_isLocalRing [IsLocalRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    ∃ (w : (t.simplyConnectedRootDatum ht).weylGroup)
      (q : Spec (CommRingCat.of A) ⟶ D.blockBigCell ρ),
      q ≫ D.blockBigCellι ρ ≫
        (leftTranslation (D.integralSection (rep w))).hom.left = p.left := by
  obtain ⟨w, hw⟩ := D.exists_inv_mul_mem_range_bigCellMul A
    (fun w => D.weylSubgroupMap ℤ (Int.castRingHom A) (rep w))
    (fun w => by rw [weylSubgroupQuotientMulEquiv_mk_weylSubgroupMap, hrep])
    (D.schemePointsMulEquiv A p)
  rw [coe_weylSubgroupMap] at hw
  exact ⟨w, (D.exists_comp_blockBigCellι_leftTranslation_eq_iff _ p).mpr hw⟩

include hrep in
/-- **The translates `n_w Ω` cover the group scheme**, for any choice of representatives `n_w` of
the elements of the Weyl group in `D.weylSubgroup ℤ`. -/
theorem exists_mem_range_blockBigCellι_leftTranslation (x : D.groupScheme.X.left) :
    ∃ w, x ∈ Set.range
      (D.blockBigCellι ρ ≫ (leftTranslation (D.integralSection (rep w))).hom.left) :=
  Scheme.exists_mem_range_of_forall_field _ (fun _ _ p =>
    D.exists_comp_blockBigCellι_leftTranslation_eq_of_isLocalRing rep hrep
      (Over.homMk p (specZIsTerminal.hom_ext _ _))) x

/-- **The open cover of the group scheme by the Weyl translates of the big cell**, for a choice of
representatives of the elements of the Weyl group in `D.weylSubgroup ℤ`. -/
abbrev bigCellOpenCover : D.groupScheme.X.left.OpenCover :=
  leftTranslationOpenCover (D.blockBigCellι ρ) (fun w => D.integralSection (rep w))
    (D.exists_mem_range_blockBigCellι_leftTranslation rep hrep)

/-- **The group scheme of a Chevalley datum is smooth over `ℤ`**, of relative dimension the rank
plus the number of roots. -/
instance smoothOfRelativeDimension_groupScheme_X_hom :
    SmoothOfRelativeDimension (t.rank + t.numRoots) D.groupScheme.X.hom := by
  refine property_hom_of_forall_exists_mem_range_leftTranslation (P := @SmoothOfRelativeDimension _)
    _ _ (D.exists_mem_range_blockBigCellι_leftTranslation _
      (D.weylSubgroupQuotientMulEquiv_mk_out_weylQuotientLift ℤ)) ?_
  infer_instance

/-- The group scheme of a Chevalley datum is smooth over `ℤ`. -/
instance smooth_groupScheme_X_hom : Smooth D.groupScheme.X.hom :=
  SmoothOfRelativeDimension.smooth (t.rank + t.numRoots) _

/-- The coordinate algebra of the group scheme of a Chevalley datum is smooth over `ℤ`. -/
instance smooth_coordinateHopfAlgebra : Algebra.Smooth ℤ D.coordinateHopfAlgebra :=
  (smoothCommHopfAlgProperty_iff _).mp <| (algebraSmooth_iff_smooth_hopfSpec ℤ _).mpr <|
    (smoothAffineGroupSchemeProperty_iff _ _).mpr D.smooth_groupScheme_X_hom

end

end TauCeti.DynkinType.ChevalleyDatum
