/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Torsor
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Orbit
import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Slice
import TauCeti.AlgebraicGeometry.Descent.Fppf.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.EquivalenceRelation
import TauCeti.CategoryTheory.MorphismProperty.Local
import TauCeti.CategoryTheory.Sites.Subcanonical

/-!
# Homogeneous quotients covered by translates of an open cell

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, `N ⊆ G` the closed subgroup
defined by a Hopf ideal `I`, and `x : Spec B ⟶ G` a morphism over `R`. If `(b, n) ↦ x b * n` is
an open immersion `Spec B × N ⟶ G` and a scheme `X` over `R` represents the fppf quotient `G / N`,
then `b ↦ x b * N` is an open chart `Spec B ⟶ X`. If the images of such maps cover `G`, then the
quotient is represented by a scheme, and the charts cover every scheme that represents it. There is
no other condition on `N`, such as flatness, and none on `R`.

The algebra map of `(b, n) ↦ x b * n` is `CommHopfAlgCat.orbitCoordinateMap`. Criteria for such maps
to be open immersions, and for their images to cover `G`, are in
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Orbit`.

## Main results

* `CommHopfAlgCat.exists_fppfHomogeneousQuotient_iso_pointsSheaf_of_isOpenImmersion`: `G / N` is
  represented by a scheme if such maps are open immersions whose images cover `G`.
* `CommHopfAlgCat.exists_fppfHomogeneousQuotient_iso_pointsSheaf_of_isOpenImmersion_of_translates`:
  `G / N` is represented by a scheme if one such map is an open immersion and translates of its
  image by points of `G` over `R` cover the points of `G` over algebraically closed fields.

For a scheme `X` that represents `G / N`:

* `CommHopfAlgCat.isPullback_mapMulEquiv_comp_representedQuotientProjection_left`: the map
  `(b, n) ↦ x b * n` is the base change of the chart `b ↦ x b * N` along the projection `G ⟶ X`.
* `CommHopfAlgCat.isOpenImmersion_mapMulEquiv_comp_representedQuotientProjection_left`: the chart is
  an open immersion if `(b, n) ↦ x b * n` is one.
* `CommHopfAlgCat.exists_mem_range_mapMulEquiv_comp_representedQuotientProjection_left`: the charts
  of a family of such `x` cover `X` if the images of the maps `(b, n) ↦ x b * n` cover `G`.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé XXII, 5.7.4, where
  translates of the open cell cover a split reductive group. Compare 5.8.2 there, which gives
  quotients by normalizers in another way.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits

universe u

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

noncomputable section

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

/-- The product of `Spec B` and the subgroup is the base change of the first projection `G × N ⟶ G`
along the point `x`. The map `Spec B × N ⟶ G × N` is `(b, n) ↦ (x b, n)`. -/
private theorem isPullback_mapMulEquiv_left {B : CommAlgCat.{u} R}
    (x : HopfAlgebra.points (R := R) (H := H) B) :
    IsPullback
      ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B)
        (B := quotient H I)).toRingHom)).asOver (Spec (CommRingCat.of R))).left
      (CartesianMonoidalCategory.lift
        ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := R) (S := R)
          (A := B) (B := quotient H I)).toRingHom)).asOver (Spec (CommRingCat.of R)) ≫
          Spec.mapMulEquiv x)
        ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := B)
          (B := quotient H I)).toRingHom)).asOver (Spec (CommRingCat.of R)))).left
      (Spec.mapMulEquiv x).left
      (fst ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
        ((Spec (CommRingCat.of (quotient H I))).asOver (Spec (CommRingCat.of R)))).left := by
  -- Both the outer square, for `B` and `N` over `R`, and the square for `G` and `N` are products.
  refine (IsPullback.of_right ?_ ?_ (Over.isPullback_snd_left_fst_left _ _)).flip
  · rw [← Over.comp_left, lift_snd, Over.w]
    simp only [OverClass.asOverHom_left, OverClass.asOver_hom, specOverSpec_over]
    -- By definition the ring homomorphism of `includeLeft` is `includeLeftRingHom`.
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct R B (quotient H I))).flip
  · rw [← Over.comp_left, ← Over.comp_left, lift_fst]

/-- The isomorphism of `Spec B × N` with the pullback of the first projection `G × N ⟶ G` along the
point `x`, given by `isPullback_mapMulEquiv_left`, followed by the projection to `G × N` and right
translation, is the spectrum of the orbit coordinate map. -/
private theorem isoPullback_hom_comp_snd_comp_rightTranslationAlong {B : CommAlgCat.{u} R}
    (x : HopfAlgebra.points (R := R) (H := H) B) :
    (isPullback_mapMulEquiv_left H I x).isoPullback.hom ≫ pullback.snd _ _ ≫
        (rightTranslationAlong ((Spec.map
          (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
          (Spec (CommRingCat.of R)))).left =
      (Spec.mapMulEquiv (WithConv.toConv (orbitCoordinateMap H I x))).left := by
  rw [IsPullback.isoPullback_hom_snd_assoc, ← Over.comp_left,
    lift_comp_rightTranslationAlong_eq_mapMulEquiv]

/-- Suppose that a morphism of schemes `q : G ⟶ X` generates an fppf covering sieve, and that its
kernel pair consists of the first projection and right translation `G × N ⟶ G`. Then `X` has a
structure morphism to `Spec R` for which it represents the fppf quotient. -/
private theorem exists_iso_pointsSheaf_of_isKernelPair_left {X : Scheme.{u}}
    (q : ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))).left ⟶ X)
    (hq : IsKernelPair q
      (fst ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
        ((Spec (CommRingCat.of (quotient H I))).asOver (Spec (CommRingCat.of R)))).left
      (rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R)))).left)
    (hcover : Sieve.generate (Presieve.singleton q) ∈ Scheme.fppfTopology X) :
    ∃ f : X ⟶ Spec (CommRingCat.of R),
      Nonempty (fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf (Over.mk f)) := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))
  have := Scheme.fppfTopology.effectiveEpi_of_generate_singleton_mem q hcover
  obtain ⟨f, hf⟩ := IsRegularEpi.exists_of_isKernelPair q hq G.hom
    ((Over.w (fst G _)).trans (Over.w (rightTranslationAlong _)).symm)
  let q' : G ⟶ Over.mk f := Over.homMk q hf
  have := (CommAlgCat.isLocallySurjective_pointsSheafFunctor_map_iff q').2 hcover
  -- `Over.forget` sends the square of `q'` to the square `hq` of underlying morphisms.
  exact ⟨f, ⟨fppfHomogeneousQuotientIsoPointsSheafOfIsKernelPair H I q'
    (.of_map_of_faithful (Over.forget _) hq)⟩⟩

/-- The first projection and right translation by the subgroup form an equivalence relation in
schemes. -/
private theorem isEquivalenceRelation_rightTranslationAlong_left :
    IsEquivalenceRelation
      (fst ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
        ((Spec (CommRingCat.of (quotient H I))).asOver (Spec (CommRingCat.of R)))).left
      (rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R)))).left := by
  have := isEquivalenceRelation_rightTranslationAlong (quotientSpecι H I).hom.hom
  rw [quotientSpecι_hom_hom] at this
  -- By the definition of `hopfSpec`, the object over `Spec R` underlying `quotientSpec H I` is
  -- `(Spec (quotient H I)).asOver (Spec R)`, and similarly for `H`.
  exact Over.isEquivalenceRelation_left (h := this)

/-- **Homogeneous quotients covered by open cells.** If the morphisms `(b, n) ↦ x i b * n` are open
immersions whose images cover the group, then the fppf quotient is represented by a scheme. -/
theorem exists_fppfHomogeneousQuotient_iso_pointsSheaf_of_isOpenImmersion {ι : Type*}
    {B : ι → CommAlgCat.{u} R}
    (x : ∀ i, HopfAlgebra.points (R := R) (H := H) (B i))
    (hopen : ∀ i, IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I (x i)).toRingHom)))
    (hcover : ∀ p : Spec (CommRingCat.of H), ∃ i,
      p ∈ Set.range (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I (x i)).toRingHom))) :
    ∃ X : Over (Spec (CommRingCat.of R)),
      Nonempty (fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X) := by
  let y i := Spec.mapMulEquiv (WithConv.toConv (orbitCoordinateMap H I (x i)))
  have hy i : (y i).left =
      Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I (x i)).toRingHom) := mapMulEquiv_left _
  have hyopen i : IsOpenImmersion (y i).left := (hy i).symm ▸ hopen i
  have hycover (p : ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))).left) :
      ∃ i, p ∈ Set.range (y i).left := by
    obtain ⟨i, hi⟩ := hcover p
    -- The scheme underlying `(Spec H).asOver (Spec R)` is `Spec H`.
    exact ⟨i, (hy i).symm ▸ hi⟩
  let e i := (isPullback_mapMulEquiv_left H I (x i)).isoPullback
  have he i := isoPullback_hom_comp_snd_comp_rightTranslationAlong H I (x i)
  obtain ⟨X, q, e', hq, hker, -, -⟩ :=
    TauCeti.AlgebraicGeometry.Spaces.quotientSpace.exists_iso_yoneda_of_isOpenImmersion_slice
      (isEquivalenceRelation_rightTranslationAlong_left H I) (fun i ↦ (Spec.mapMulEquiv (x i)).left)
      (fun i ↦ by
        rw [(Iso.eq_inv_comp (e i)).2 (he i)]
        infer_instance)
      (fun p ↦ by
        obtain ⟨i, z, hz⟩ := hycover p
        exact ⟨i, (e i).hom z, by rw [← Scheme.Hom.comp_apply, he, hz]⟩)
  have : Presheaf.IsLocallySurjective Scheme.fppfTopology (yoneda.map q) := by
    rw [← hq]
    infer_instance
  -- By definition the map of presheaves underlying `uliftYoneda.map q` is `yoneda.map q` whiskered
  -- with `uliftFunctor`.
  obtain ⟨f, hf⟩ := exists_iso_pointsSheaf_of_isKernelPair_left H I q hker
    (Sheaf.isLocallySurjective_uliftYoneda_map_iff.{u}.1
      ((Sheaf.isLocallySurjective_sheafToPresheaf_map_iff _).1
        ((Presheaf.isLocallySurjective_whiskerRight_uliftFunctor_iff _ _).2 this)))
  exact ⟨Over.mk f, hf⟩

/-- **Homogeneous quotients covered by translates of an open cell.** If `(b, n) ↦ x b * n` is an
open immersion, and every point of the group over an algebraically closed field `K` has the form
`g i * x b * n` for one of the given points `g i` over `R`, then the fppf quotient is represented by
a scheme. -/
theorem exists_fppfHomogeneousQuotient_iso_pointsSheaf_of_isOpenImmersion_of_translates {ι : Type*}
    {B : CommAlgCat.{u} R} (x : HopfAlgebra.points (R := R) (H := H) B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I x).toRingHom))]
    (g : ι → HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (hcover : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K]
      (y : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R K)),
      ∃ (i : ι) (b : B ⟶ CommAlgCat.of R K), (HopfAlgebra.mapPoints (H := H) b x)⁻¹ *
        (HopfAlgebra.extendPoint H (CommAlgCat.of R K) (g i))⁻¹ * y ∈
          quotientPointsSubgroup H I (CommAlgCat.of R K)) :
    ∃ X : Over (Spec (CommRingCat.of R)),
      Nonempty (fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X) := by
  refine exists_fppfHomogeneousQuotient_iso_pointsSheaf_of_isOpenImmersion H I
    (fun i ↦ HopfAlgebra.extendPoint H B (g i) * x)
    (fun i ↦ isOpenImmersion_specMap_orbitCoordinateMap_extendPoint_mul H I (g i) x)
    (exists_mem_range_specMap_orbitCoordinateMap H I _ fun K _ _ _ y ↦ ?_)
  obtain ⟨i, b, hb⟩ := hcover K y
  exact ⟨i, b, by rwa [map_mul, HopfAlgebra.mapPoints_extendPoint b (g i), mul_inv_rev]⟩

section Charts

variable {X : Over (Spec (CommRingCat.of R))}
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

/-- **Charts of a homogeneous quotient pull back to the group.** For a scheme `X` that represents
the quotient by the subgroup `N`, the map `(b, n) ↦ x b * n` is the base change of the chart
`b ↦ x b * N` along the quotient projection, and `(b, n) ↦ b` is the other projection. -/
theorem isPullback_mapMulEquiv_comp_representedQuotientProjection_left {B : CommAlgCat.{u} R}
    (x : HopfAlgebra.points (R := R) (H := H) B) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B)
        (B := quotient H I)).toRingHom))
      (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I x).toRingHom))
      (Spec.mapMulEquiv x ≫ representedQuotientProjection H I e).left
      (representedQuotientProjection H I e).left := by
  have h := (isPullback_mapMulEquiv_left H I x).flip.paste_horiz
    ((isPullback_representedQuotientTorsor H I e).map (Over.forget _)).flip
  simp only [Over.forget_map] at h
  rw [← Over.comp_left, lift_comp_rightTranslationAlong_eq_mapMulEquiv, mapMulEquiv_left] at h
  simp only [OverClass.asOverHom_left, ← Over.comp_left, ← AlgHom.toRingHom_eq_coe] at h
  -- The scheme underlying `(Spec A).asOver (Spec R)` is `Spec A`, for each algebra `A` here.
  exact h.flip

/-- If `(b, n) ↦ x b * n` is an open immersion, then so is the chart `b ↦ x b * N` of a scheme
that represents the quotient by the subgroup `N`. -/
theorem isOpenImmersion_mapMulEquiv_comp_representedQuotientProjection_left
    {B : CommAlgCat.{u} R} (x : HopfAlgebra.points (R := R) (H := H) B)
    [hx : IsOpenImmersion (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I x).toRingHom))] :
    IsOpenImmersion (Spec.mapMulEquiv x ≫ representedQuotientProjection H I e).left := by
  have := MorphismProperty.isLocalAtTarget_fppfPrecoverage_of_descendsAlong @IsOpenImmersion
  exact MorphismProperty.of_isPullback_of_generate_singleton_mem_toGrothendieck
    (P := @IsOpenImmersion) (isPullback_mapMulEquiv_comp_representedQuotientProjection_left H I e x)
    (generate_singleton_representedQuotientProjection_left_mem_fppfTopology H I e) hx

/-- If the images of the maps `(b, n) ↦ x i b * n` cover the group, then the charts `b ↦ x i b * N`
cover every scheme that represents the quotient by the subgroup `N`. -/
theorem exists_mem_range_mapMulEquiv_comp_representedQuotientProjection_left {ι : Type*}
    {B : ι → CommAlgCat.{u} R} (x : ∀ i, HopfAlgebra.points (R := R) (H := H) (B i))
    (hcover : ∀ p : Spec (CommRingCat.of H), ∃ i,
      p ∈ Set.range (Spec.map (CommRingCat.ofHom (orbitCoordinateMap H I (x i)).toRingHom)))
    (y : X.left) :
    ∃ i, y ∈ Set.range (Spec.mapMulEquiv (x i) ≫ representedQuotientProjection H I e).left := by
  obtain ⟨p, rfl⟩ := (representedQuotientProjection H I e).left.surjective y
  obtain ⟨i, hi⟩ := hcover p
  exact ⟨i, (Scheme.Pullback.range_snd_of_isPullback
    (isPullback_mapMulEquiv_comp_representedQuotientProjection_left H I e (x i))).le hi⟩

end Charts

end

end CommHopfAlgCat
