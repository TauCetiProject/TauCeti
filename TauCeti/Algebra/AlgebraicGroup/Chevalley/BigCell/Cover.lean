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
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Smooth
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# The Weyl translates of the big cell cover a Chevalley group scheme

Let `G` be the group scheme over `ℤ` of a Chevalley datum `D`, and `Ω ⊆ G` its big cell: the open
subscheme where the leading weight-block minors are units, onto which multiplication
`U⁻ × T × U ⟶ Ω` is an isomorphism (`ChevalleyDatum.isIso_specMap_bigCellParametrization`). For an
integral point `n` of `G`, the translate `n Ω` is the open immersion
`ChevalleyDatum.bigCellTranslateι n`. This file proves that the translates `n_w Ω`, for any choice
of representatives `n_w` over `ℤ` of the elements of the Weyl group, form an open cover of the
scheme `G`. Since `Ω` is smooth over `ℤ` of relative dimension the rank plus the number of roots, so
is `G`.

A morphism `Spec A ⟶ G` over `ℤ` with point `g` factors through `n Ω` exactly when `n⁻¹ g` is a
product of points of `U⁻`, `T` and `U` over `A`
(`ChevalleyDatum.exists_comp_bigCellTranslateι_eq_iff`). For a local ring `A` some `n_w` has this
property by `ChevalleyDatum.exists_inv_mul_mem_range_bigCellMul`, and the residue fields of `G` give
the cover. This is a cover of the scheme: over a general ring, a point need not lie in one
translate.

## Main definitions

* `ChevalleyDatum.bigCellTranslateι`: the translate of the big cell by an integral point, as an open
  immersion into the group scheme.
* `ChevalleyDatum.bigCellOpenCover`: the open cover of the group scheme by the translates of the big
  cell by representatives of the Weyl group.

## Main results

* `ChevalleyDatum.exists_comp_bigCellTranslateι_eq_iff`: the points of a translate over every
  commutative ring.
* `ChevalleyDatum.exists_comp_bigCellTranslateι_eq_of_isLocalRing`: a point over a local ring lies
  in one translate.
* `ChevalleyDatum.exists_mem_range_bigCellTranslateι`: the translates cover the group scheme.
* `ChevalleyDatum.smoothOfRelativeDimension_groupScheme_X_hom`: the group scheme is smooth over `ℤ`
  of relative dimension `t.rank + t.numRoots`; in particular it is smooth
  (`ChevalleyDatum.smooth_groupScheme_X_hom`), and so is its coordinate algebra
  (`ChevalleyDatum.smooth_coordinateHopfAlgebra`).

## References

* B. Conrad, *Reductive group schemes*, Corollary 1.4.14 and Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv
open TauCeti.UniversalEnvelopingAlgebra
open scoped CategoryTheory.MonObj

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

local notation "ρ" => orderedWeightBlockEquiv (t.weightDegree ht) D.weight

/-- **The translate of the big cell by an integral point** `n`: the inclusion of the big cell in the
group scheme followed by left translation by `n`. -/
def bigCellTranslateι (n : D.points ℤ) : D.blockBigCell ρ ⟶ D.groupScheme.X.left :=
  D.blockBigCellι ρ ≫ (leftTranslation (D.integralSection n)).hom.left

/-- The translate of the big cell is its inclusion followed by left translation. -/
theorem bigCellTranslateι_def (n : D.points ℤ) :
    D.bigCellTranslateι n =
      D.blockBigCellι ρ ≫ (leftTranslation (D.integralSection n)).hom.left :=
  (rfl)

/-- The translates of the big cell are open. -/
instance isOpenImmersion_bigCellTranslateι (n : D.points ℤ) :
    IsOpenImmersion (D.bigCellTranslateι n) := by
  rw [bigCellTranslateι_def]
  infer_instance

/-- The translate by the identity is the big cell. -/
@[simp]
theorem bigCellTranslateι_one : D.bigCellTranslateι 1 = D.blockBigCellι ρ := by
  rw [bigCellTranslateι_def, map_one, leftTranslation_one_hom, Over.id_left, Category.comp_id]

/-- The translates of the big cell have the same structure morphism to `Spec ℤ` as the big cell. -/
@[reassoc (attr := simp↓)]
theorem bigCellTranslateι_comp_groupScheme_X_hom (n : D.points ℤ) :
    D.bigCellTranslateι n ≫ D.groupScheme.X.hom = D.blockBigCellι ρ ≫ D.groupScheme.X.hom := by
  rw [bigCellTranslateι_def, Category.assoc, Over.w]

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
          CommRingCat.ofHom (D.evalRingHom g) := by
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
theorem exists_comp_bigCellTranslateι_eq_iff (n : D.points ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    (∃ q : Spec (CommRingCat.of A) ⟶ D.blockBigCell ρ, q ≫ D.bigCellTranslateι n = p.left) ↔
      ((D.pointsPresentation ℤ).map (D.pointsPresentation A) (Int.castRingHom A) n)⁻¹ *
        D.schemePointsMulEquiv A p ∈ Set.range (D.bigCellMul A) := by
  let e := leftTranslation (D.integralSection n)
  obtain ⟨p, rfl⟩ : ∃ p', p' ≫ e.hom = p := ⟨p ≫ e.inv, by simp only [Category.assoc,
    Iso.inv_hom_id, Category.comp_id]⟩
  rw [schemePointsMulEquiv_comp_leftTranslation, inv_mul_cancel_left,
    ← exists_comp_blockBigCellι_eq_iff]
  simp only [bigCellTranslateι_def, Over.comp_left, ← Category.assoc]
  exact exists_congr fun q => cancel_mono e.hom.left

variable (rep : (t.simplyConnectedRootDatum ht).weylGroup → D.weylSubgroup ℤ)
  (hrep : ∀ w, D.weylSubgroupQuotientMulEquiv ℤ (QuotientGroup.mk (rep w)) = w)

include hrep in
/-- **A point over a local ring lies in one of the translates `n_w Ω`**, for any choice of
representatives `n_w` over `ℤ` of the elements of the Weyl group. -/
theorem exists_comp_bigCellTranslateι_eq_of_isLocalRing [IsLocalRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    ∃ (w : (t.simplyConnectedRootDatum ht).weylGroup)
      (q : Spec (CommRingCat.of A) ⟶ D.blockBigCell ρ),
      q ≫ D.bigCellTranslateι (rep w) = p.left := by
  obtain ⟨w, hw⟩ := D.exists_inv_mul_mem_range_bigCellMul A
    (fun w => D.weylSubgroupMap ℤ (Int.castRingHom A) (rep w))
    (fun w => by rw [weylSubgroupQuotientMulEquiv_mk_weylSubgroupMap, hrep])
    (D.schemePointsMulEquiv A p)
  rw [coe_weylSubgroupMap] at hw
  exact ⟨w, (D.exists_comp_bigCellTranslateι_eq_iff _ p).mpr hw⟩

include hrep in
/-- **The translates `n_w Ω` cover the group scheme**, for any choice of representatives `n_w` over
`ℤ` of the elements of the Weyl group. -/
theorem exists_mem_range_bigCellTranslateι (x : D.groupScheme.X.left) :
    ∃ w, x ∈ Set.range (D.bigCellTranslateι (rep w)) := by
  -- Stated for a variable `k`: the residue field carries a second `ℤ`-algebra structure.
  have h (k : Type) [CommRing k] [IsLocalRing k]
      (f : Spec (CommRingCat.of k) ⟶ D.groupScheme.X.left) :
      ∃ w, ∃ q : Spec (CommRingCat.of k) ⟶ D.blockBigCell ρ, q ≫ D.bigCellTranslateι (rep w) = f :=
    D.exists_comp_bigCellTranslateι_eq_of_isLocalRing rep hrep
      (Over.homMk f (specZIsTerminal.hom_ext _ _))
  obtain ⟨w, q, hq⟩ := h _ (D.groupScheme.X.left.fromSpecResidueField x)
  refine ⟨w, q default, ?_⟩
  rw [← Scheme.Hom.comp_apply, hq]
  exact D.groupScheme.X.left.fromSpecResidueField_apply x _

/-- **The open cover of the group scheme by the Weyl translates of the big cell**, for a choice of
representatives over `ℤ` of the elements of the Weyl group. -/
@[expose, simps! I₀ X f]
def bigCellOpenCover : D.groupScheme.X.left.OpenCover :=
  .mkOfCovers (t.simplyConnectedRootDatum ht).weylGroup (fun _ => D.blockBigCell ρ)
    (fun w => D.bigCellTranslateι (rep w)) (D.exists_mem_range_bigCellTranslateι rep hrep)

/-- **The group scheme of a Chevalley datum is smooth over `ℤ`**, of relative dimension the rank
plus the number of roots. -/
instance smoothOfRelativeDimension_groupScheme_X_hom :
    SmoothOfRelativeDimension (t.rank + t.numRoots) D.groupScheme.X.hom := by
  let rep w := (D.weylQuotientLift ℤ w).out
  have hrep w : D.weylSubgroupQuotientMulEquiv ℤ (QuotientGroup.mk (rep w)) = w := by
    rw [QuotientGroup.out_eq', weylSubgroupQuotientMulEquiv_weylQuotientLift]
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension _)
    (D.bigCellOpenCover rep hrep) fun w => ?_
  -- The members of the cover are the translates by definition.
  have h : SmoothOfRelativeDimension (t.rank + t.numRoots)
      (D.bigCellTranslateι (rep w) ≫ D.groupScheme.X.hom) := by
    rw [bigCellTranslateι_comp_groupScheme_X_hom]
    infer_instance
  exact h

/-- The group scheme of a Chevalley datum is smooth over `ℤ`. -/
instance smooth_groupScheme_X_hom : Smooth D.groupScheme.X.hom :=
  SmoothOfRelativeDimension.smooth (t.rank + t.numRoots) _

/-- The coordinate algebra of the group scheme of a Chevalley datum is smooth over `ℤ`. -/
instance smooth_coordinateHopfAlgebra : Algebra.Smooth ℤ D.coordinateHopfAlgebra :=
  (smoothCommHopfAlgProperty_iff _).mp <| (algebraSmooth_iff_smooth_hopfSpec ℤ _).mpr <|
    (smoothAffineGroupSchemeProperty_iff _ _).mpr D.smooth_groupScheme_X_hom

end

end TauCeti.DynkinType.ChevalleyDatum
