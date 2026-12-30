/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Points
import TauCeti.Algebra.Algebra.Hom
import TauCeti.AlgebraicGeometry.GroupScheme.Translation
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# The Weyl translates of the open cell cover the group scheme of a toral extension

Let `G` be the group scheme over `ℤ` of a toral extension `E` of a Chevalley datum `D`, with torus
`T`, and let `Ω ⊆ G` be its open cell: the image of the open immersion `U⁻ × T × U → G`
(`ToralExtension.isOpenImmersion_bigCellι`). For an integral point `n` of `G`, the translate `n Ω`
is the open immersion `ToralExtension.bigCellTranslateι n`. This file proves that the translates
`n_w Ω`, for any choice of representatives `n_w` over `ℤ` of the elements of the Weyl group, form an
open cover of the scheme `G`. Since `Ω` is smooth over `ℤ`, of relative dimension the rank of `T`
plus the number of roots, so is `G`.

A morphism `Spec A ⟶ G` over `ℤ` with point `g` factors through `n Ω` exactly when `n⁻¹ g` is a
product of points of `U⁻`, `T` and `U` over `A`
(`ToralExtension.exists_comp_bigCellTranslateι_eq_iff`). For a local ring `A` some `n_w` has this
property by `ToralExtension.exists_inv_mul_mem_range_bigCellMul`, and the residue fields of `G` give
the cover. For the group scheme of `D` itself this is `ChevalleyDatum.bigCellOpenCover`.

## Main definitions

* `ToralExtension.bigCellTranslateι`: the translate of the open cell by an integral point, as an
  open immersion into the group scheme.
* `ToralExtension.bigCellOpenCover`: the open cover of the group scheme by the translates of the
  open cell by representatives of the Weyl group.

## Main results

* `ToralExtension.exists_comp_bigCellTranslateι_eq_iff`: the points of a translate over every
  commutative ring.
* `ToralExtension.exists_comp_bigCellTranslateι_eq_of_isLocalRing`: a point over a local ring lies
  in one translate.
* `ToralExtension.exists_mem_range_bigCellTranslateι`: the translates cover the group scheme.
* `ToralExtension.smoothOfRelativeDimension_groupScheme_X_hom`: the group scheme is smooth over `ℤ`,
  of relative dimension the rank of the torus plus the number of roots; in particular it is smooth
  (`ToralExtension.smooth_groupScheme_X_hom`).

## References

* B. Conrad, *Reductive group schemes*, Corollary 1.4.14 and Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv
open TauCeti.UniversalEnvelopingAlgebra
open scoped CategoryTheory.MonObj

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

noncomputable section

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {κ : Type} [Fintype κ]
variable (E : D.ToralExtension κ)

/-- **The translate of the open cell by an integral point** `n`: multiplication `U⁻ × T × U → G`
followed by left translation by `n`. -/
def bigCellTranslateι (n : E.points ℤ) :
    Spec (CommRingCat.of (t.BigCellCoordinateRing κ)) ⟶ E.groupScheme.X.left :=
  E.bigCellι ≫ (leftTranslation (E.integralSection n)).hom.left

/-- The translate of the open cell is its inclusion followed by left translation. -/
theorem bigCellTranslateι_def (n : E.points ℤ) :
    E.bigCellTranslateι n = E.bigCellι ≫ (leftTranslation (E.integralSection n)).hom.left :=
  (rfl)

/-- The translates of the open cell are open. -/
instance isOpenImmersion_bigCellTranslateι (n : E.points ℤ) :
    IsOpenImmersion (E.bigCellTranslateι n) := by
  rw [bigCellTranslateι_def]
  infer_instance

/-- The translate by the identity is the open cell. -/
@[simp]
theorem bigCellTranslateι_one : E.bigCellTranslateι 1 = E.bigCellι := by
  rw [bigCellTranslateι_def, map_one, leftTranslation_one_hom, Over.id_left, Category.comp_id]

/-- The translates of the open cell have the same structure morphism to `Spec ℤ` as the open
cell. -/
@[reassoc (attr := simp↓)]
theorem bigCellTranslateι_comp_groupScheme_X_hom (n : E.points ℤ) :
    E.bigCellTranslateι n ≫ E.groupScheme.X.hom = E.bigCellι ≫ E.groupScheme.X.hom := by
  rw [bigCellTranslateι_def, Category.assoc, Over.w]

variable {A : Type} [CommRing A]

/-- On scheme-valued points, `U⁻ × T × U → G` sends a point `F` of `U⁻ × T × U` to the
specialization of the generic point of the big cell along `F`. -/
theorem specMap_comp_bigCellι (F : t.BigCellCoordinateRing κ →+* A) :
    Spec.map (CommRingCat.ofHom F) ≫ E.bigCellι =
      ((E.schemePointsMulEquiv A).symm
        ((E.pointsPresentation _).map (E.pointsPresentation A) F E.genericBigCellPoint)).left := by
  have h := E.mulEquiv_comp_bigCellEval F.toIntAlgHom'
  rw [RingHom.toIntAlgHom'_toRingHom] at h
  have hF : (F.toIntAlgHom'.comp E.bigCellEval).toRingHom = F.comp E.bigCellEval.toRingHom :=
    RingHom.ext fun _ => RingHom.toIntAlgHom'_apply F _
  rw [schemePointsMulEquiv_symm_apply_left, ← h, MulEquiv.symm_apply_apply, ofConv_toConv, hF,
    bigCellι_def, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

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
theorem exists_comp_bigCellTranslateι_eq_iff (n : E.points ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) :
    (∃ q : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (t.BigCellCoordinateRing κ)),
      q ≫ E.bigCellTranslateι n = p.left) ↔
      ((E.pointsPresentation ℤ).map (E.pointsPresentation A) (Int.castRingHom A) n)⁻¹ *
        E.schemePointsMulEquiv A p ∈ Set.range (E.bigCellMul A) := by
  rw [bigCellTranslateι_def]
  refine (AlgebraicGeometry.exists_comp_leftTranslation_hom_left_eq_iff _ _ p).trans ?_
  refine (E.exists_comp_bigCellι_eq_iff _).trans ?_
  rw [map_mul, map_inv, toUnit_comp_integralSection, MulEquiv.apply_symm_apply]

variable (rep : (t.simplyConnectedRootDatum ht).weylGroup → D.weylSubgroup ℤ)
  (hrep : ∀ w, D.weylSubgroupQuotientMulEquiv ℤ (QuotientGroup.mk (rep w)) = w)

include hrep in
/-- **A point over a local ring lies in one of the translates `n_w Ω`**, for any choice of
representatives `n_w` over `ℤ` of the elements of the Weyl group. -/
theorem exists_comp_bigCellTranslateι_eq_of_isLocalRing [IsLocalRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) :
    ∃ (w : (t.simplyConnectedRootDatum ht).weylGroup)
      (q : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (t.BigCellCoordinateRing κ))),
      q ≫ E.bigCellTranslateι (E.pointsInclusion ℤ (rep w)) = p.left := by
  obtain ⟨w, hw⟩ := E.exists_inv_mul_mem_range_bigCellMul A
    (fun w => D.weylSubgroupMap ℤ (Int.castRingHom A) (rep w))
    (fun w => by rw [weylSubgroupQuotientMulEquiv_mk_weylSubgroupMap, hrep])
    (E.schemePointsMulEquiv A p)
  refine ⟨w, (E.exists_comp_bigCellTranslateι_eq_iff _ p).mpr ?_⟩
  rwa [E.map_pointsInclusion (Int.castRingHom A), ← coe_weylSubgroupMap]

include hrep in
/-- **The translates `n_w Ω` cover the group scheme**, for any choice of representatives `n_w` over
`ℤ` of the elements of the Weyl group. -/
theorem exists_mem_range_bigCellTranslateι (x : E.groupScheme.X.left) :
    ∃ w, x ∈ Set.range (E.bigCellTranslateι (E.pointsInclusion ℤ (rep w))) := by
  -- Stated for a variable `k`: the residue field carries a second `ℤ`-algebra structure.
  have h (k : Type) [CommRing k] [IsLocalRing k]
      (f : Spec (CommRingCat.of k) ⟶ E.groupScheme.X.left) :
      ∃ w, ∃ q : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (t.BigCellCoordinateRing κ)),
        q ≫ E.bigCellTranslateι (E.pointsInclusion ℤ (rep w)) = f :=
    E.exists_comp_bigCellTranslateι_eq_of_isLocalRing rep hrep
      (Over.homMk f (specZIsTerminal.hom_ext _ _))
  obtain ⟨w, q, hq⟩ := h _ (E.groupScheme.X.left.fromSpecResidueField x)
  refine ⟨w, q default, ?_⟩
  rw [← Scheme.Hom.comp_apply, hq]
  exact E.groupScheme.X.left.fromSpecResidueField_apply x _

/-- **The open cover of the group scheme of a toral extension by the Weyl translates of the open
cell**, for a choice of representatives over `ℤ` of the elements of the Weyl group. -/
@[expose, simps! I₀ X f]
def bigCellOpenCover : E.groupScheme.X.left.OpenCover :=
  .mkOfCovers (t.simplyConnectedRootDatum ht).weylGroup
    (fun _ => Spec (CommRingCat.of (t.BigCellCoordinateRing κ)))
    (fun w => E.bigCellTranslateι (E.pointsInclusion ℤ (rep w)))
    (E.exists_mem_range_bigCellTranslateι rep hrep)

/-- **The group scheme of a toral extension is smooth over `ℤ`**, of relative dimension the rank of
the torus plus the number of roots. -/
instance smoothOfRelativeDimension_groupScheme_X_hom :
    SmoothOfRelativeDimension (Fintype.card κ + t.numRoots) E.groupScheme.X.hom := by
  let rep w := (D.weylQuotientLift ℤ w).out
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension _)
    (E.bigCellOpenCover rep (D.weylSubgroupQuotientMulEquiv_mk_out_weylQuotientLift ℤ)) fun w => ?_
  -- The members of the cover are the translates by definition.
  have h : SmoothOfRelativeDimension (Fintype.card κ + t.numRoots)
      (E.bigCellTranslateι (E.pointsInclusion ℤ (rep w)) ≫ E.groupScheme.X.hom) := by
    rw [bigCellTranslateι_comp_groupScheme_X_hom]
    infer_instance
  exact h

omit [Fintype κ] in
/-- The group scheme of a toral extension is smooth over `ℤ`. -/
instance smooth_groupScheme_X_hom [Finite κ] : Smooth E.groupScheme.X.hom :=
  have := Fintype.ofFinite κ
  SmoothOfRelativeDimension.smooth (Fintype.card κ + t.numRoots) _

end

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension
