/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Orbit
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Orbit maps of closed subgroups on spectra

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, `N ⊆ G` the closed subgroup
defined by a Hopf ideal `I`, and `x : Spec B ⟶ G` a morphism over `R`. The spectrum of
`CommHopfAlgCat.orbitCoordinateMap H I x` is the morphism `Spec B × N ⟶ G`, `(b, n) ↦ x b * n`. This
file proves this and gives criteria for such morphisms to be open immersions and to cover `G`.

## Main results

* `CommHopfAlgCat.lift_mapMulEquiv_comp_rightTranslationAlong`: on points with values in an
  `R`-algebra, right translation `G × N ⟶ G` is `(g, n) ↦ g * n`.
* `CommHopfAlgCat.lift_comp_rightTranslationAlong_eq_mapMulEquiv`: the spectrum of the orbit
  coordinate map is `(b, n) ↦ (x b, n)` followed by right translation.
* `CommHopfAlgCat.isOpenImmersion_specMap_orbitCoordinateMap_extendPoint_mul`: if
  `(b, n) ↦ x b * n` is an open immersion, then so is `(b, n) ↦ g * x b * n` for every point `g` of
  `G` over `R`.
* `CommHopfAlgCat.exists_mem_range_specMap_orbitCoordinateMap`: the images of such morphisms cover
  `G` if they cover its points over algebraically closed fields.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory

universe u v

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

section Translation

open scoped CategoryTheory.MonObj

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

/-- On affine points, the right action multiplies by the image of the subgroup point. -/
@[reassoc]
theorem lift_mapMulEquiv_comp_rightTranslationAlong (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := H) A)
    (n : HopfAlgebra.points (R := R) (H := quotient H I) A) :
    lift (Spec.mapMulEquiv g) (Spec.mapMulEquiv n) ≫ rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R))) =
      Spec.mapMulEquiv (g * quotientPointsHom H I A n) := by
  rw [lift_comp_rightTranslationAlong,
    ← mapMulEquiv_mapDomain A (mkQuotient H I).hom n,
    ← coe_quotientPointsHom H I A]
  exact (map_mul Spec.mapMulEquiv g (quotientPointsHom H I A n)).symm

/-- The morphism `(b, n) ↦ (x b, n)` from the product of `Spec B` and the subgroup defined by `I`,
followed by right translation `(g, n) ↦ g * n`, is the spectrum of the orbit coordinate map. -/
theorem lift_comp_rightTranslationAlong_eq_mapMulEquiv {B : CommAlgCat.{u} R}
    (x : HopfAlgebra.points (R := R) (H := H) B) :
    CartesianMonoidalCategory.lift
        ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := R) (S := R)
          (A := B) (B := quotient H I)).toRingHom)).asOver (Spec (CommRingCat.of R)) ≫
          Spec.mapMulEquiv x)
        ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := B)
          (B := quotient H I)).toRingHom)).asOver (Spec (CommRingCat.of R))) ≫
      rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R))) =
      Spec.mapMulEquiv (WithConv.toConv (orbitCoordinateMap H I x)) := by
  let A := CommAlgCat.of R (B ⊗[R] quotient H I)
  -- The second projection of `Spec B × N` is the point of `N` given by `includeRight`: both
  -- morphisms over `Spec R` have `Spec.map` of `includeRight` as underlying morphism.
  have hsnd : Spec.mapMulEquiv (R := R) (S := quotient H I) (T := A)
      (WithConv.toConv Algebra.TensorProduct.includeRight) =
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := B)
        (B := quotient H I)).toRingHom)).asOver (Spec (CommRingCat.of R)) :=
    Over.OverMorphism.ext (mapMulEquiv_left _)
  have h := toConv_comp_orbitCoordinateMap H I (A := A) x (AlgHom.id R _)
  simp only [AlgHom.id_comp] at h
  have h' := lift_mapMulEquiv_comp_rightTranslationAlong H I A
    (HopfAlgebra.mapPoints (H := H) (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft) x)
    (WithConv.toConv Algebra.TensorProduct.includeRight)
  rw [mapMulEquiv_mapValue, CommAlgCat.hom_ofHom, hsnd, quotientPointsHom_apply, ← h] at h'
  exact h'

end Translation

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{v} R) (I : HopfIdeal R H)

/-- If `(b, n) ↦ x b * n` is an open immersion, then so is `(b, n) ↦ g * x b * n` for every point
`g` of the group over the ground ring. -/
theorem isOpenImmersion_specMap_orbitCoordinateMap_extendPoint_mul {B : CommAlgCat.{v} R}
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (x : HopfAlgebra.points (R := R) (H := H) B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I x).toRingHom))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (orbitCoordinateMap H I (HopfAlgebra.extendPoint H B g * x)).toRingHom)) := by
  rw [orbitCoordinateMap_extendPoint_mul]
  let e := (HopfAlgebra.leftTranslationAlgEquiv g).toRingEquiv.toCommRingCatIso
  have h : IsOpenImmersion (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I x).toRingHom) ≫
      Spec.map e.hom) := inferInstance
  rw [← Spec.map_comp, RingEquiv.toCommRingCatIso_hom, ← CommRingCat.ofHom_comp] at h
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, AlgEquiv.toAlgHom_toRingHom,
    AlgEquiv.toRingEquiv_toRingHom] using h

/-- Let `x i` be points of the group with values in `B i`. If every point of the group with values
in an algebraically closed field over `R` has the form `x i b * n`, with `n` in the subgroup, then
the images of the maps `(b, n) ↦ x i b * n` cover the group. -/
theorem exists_mem_range_specMap_orbitCoordinateMap {ι : Type*} {B : ι → CommAlgCat.{v} R}
    (x : ∀ i, HopfAlgebra.points (R := R) (H := H) (B i))
    (hcover : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra R K]
      (y : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R K)),
      ∃ (i : ι) (b : B i ⟶ CommAlgCat.of R K), (HopfAlgebra.mapPoints (H := H) b (x i))⁻¹ * y ∈
        quotientPointsSubgroup H I (CommAlgCat.of R K))
    (p : Spec (CommRingCat.of H)) :
    ∃ i, p ∈ Set.range (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I (x i)).toRingHom)) := by
  obtain ⟨K, _, _, _, y, hy⟩ := Spec.exists_forall_specMap_apply_eq R p
  obtain ⟨i, hb⟩ := hcover K (WithConv.toConv y)
  obtain ⟨f, hf⟩ := (exists_comp_orbitCoordinateMap_eq_iff H I (A := CommAlgCat.of R K)
    (x i) (WithConv.toConv y)).2 hb
  refine ⟨i, Spec.map (CommRingCat.ofHom f.toRingHom) default, ?_⟩
  rw [WithConv.ofConv_toConv] at hf
  rw [← hy default, ← hf]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, CommRingCat.ofHom_comp,
    Spec.map_comp, Scheme.Hom.comp_apply]

end CommHopfAlgCat
