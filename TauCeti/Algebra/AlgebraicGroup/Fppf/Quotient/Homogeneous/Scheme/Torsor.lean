/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.EquivalenceRelation

/-!
# The kernel pair of a represented homogeneous quotient

For an affine group scheme `G` and a closed subgroup `N`, a scheme representing the
fppf quotient `G/N` has quotient projection with kernel pair `G × N`. The isomorphism
sends `(g, n)` to `(g, gn)`; its second component is `TauCeti.rightTranslationAlong` for the
inclusion `N ⟶ G`, the underlying morphism of `TauCeti.CommHopfAlgCat.quotientSpecι`. This gives the
scheme-level torsor identity, retaining all equations on arbitrary test algebras, without
smoothness or reducedness assumptions.

The coset-fibre criterion is supplied by
`CommHopfAlgCat.mapMulEquiv_comp_representedQuotientProjection_eq_iff`; full faithfulness
of the affine fppf functor of points turns it into a categorical pullback square.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, quotient sheaves and homogeneous spaces.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §14.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

variable {X : Over (Spec (CommRingCat.of R))}
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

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

/-- The right subgroup action fixes the represented quotient projection. -/
@[reassoc]
theorem rightTranslationAlong_comp_representedQuotientProjection :
    rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R))) ≫ representedQuotientProjection H I e =
      fst _ _ ≫ representedQuotientProjection H I e := by
  apply CommAlgCat.over_hom_ext_of_spec
  intro A p
  let g := Spec.mapMulEquiv.symm (p ≫ fst _ _)
  let n := Spec.mapMulEquiv.symm (p ≫ snd _ _)
  have hp : p = lift (Spec.mapMulEquiv g) (Spec.mapMulEquiv n) := by
    apply CartesianMonoidalCategory.hom_ext _ _ <;> simp [g, n]
  rw [hp, lift_mapMulEquiv_comp_rightTranslationAlong_assoc, lift_fst_assoc]
  exact mapMulEquiv_mul_comp_representedQuotientProjection H I e g
    ⟨quotientPointsHom H I A n, quotientPointsHom_mem_quotientPointsSubgroup H I A n⟩

/-- The closed subgroup `Spec(H ⧸ I) ⟶ G` maps to the base point of `G/I`: followed by the
represented quotient projection, it factors through the unit of `G`. -/
@[reassoc]
theorem quotientSpecι_hom_hom_comp_representedQuotientProjection :
    (quotientSpecι H I).hom.hom ≫ representedQuotientProjection H I e =
      toUnit _ ≫ η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] ≫
        representedQuotientProjection H I e := by
  rw [quotientSpecι_hom_hom]
  exact comp_eq_toUnit_comp_one_of_rightTranslationAlong_comp_eq _ _
    (rightTranslationAlong_comp_representedQuotientProjection H I e)

/-- The kernel pair of the quotient projection is `G × N`, with maps `(g,n) ↦ g` and
`(g,n) ↦ gn`. This is a pullback in schemes over the ground ring. -/
theorem isPullback_representedQuotientTorsor :
    IsPullback (fst _ _)
      (rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R))))
      (representedQuotientProjection H I e) (representedQuotientProjection H I e) := by
  have : Mono ((Spec.map
      (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
      (Spec (CommRingCat.of R))) := by
    rw [← quotientSpecι_hom_hom]
    exact quotientSpecι_hom_mono H I
  have := jointlyMono₂_rightTranslationAlong ((Spec.map
    (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
    (Spec (CommRingCat.of R)))
  let F := CommAlgCat.pointsSheafFunctor R ⋙
    sheafToPresheaf (CommAlgCat.fppfTopology R) (Type (u + 1))
  apply IsPullback.of_map_of_faithful F
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨⟨A⟩⟩
  have hmap {Y Z : Over (Spec (CommRingCat.of R))} (f : Y ⟶ Z) :
      (F.map f).app (op (op A)) =
        (↾fun p : ULift.{u + 1, u}
          ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ Y) ↦
          ULift.up (p.down ≫ f)) := by
    apply ConcreteCategory.hom_ext
    rintro ⟨p⟩
    exact CommAlgCat.pointsSheafFunctor_map_hom_app f (op (op A)) p
  simp only [hmap]
  -- `hmap` expresses the maps on `ULift` hom types, but the goal retains `F.obj` objects.
  -- `erw` unfolds these points-sheaf object wrappers to match `Types.isPullback_iff`.
  erw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext _ _
    intro p
    exact ULift.ext (congrArg (fun f ↦ p.down ≫ f)
      (rightTranslationAlong_comp_representedQuotientProjection H I e).symm)
  · rintro ⟨p⟩ ⟨p'⟩ ⟨hp, ha⟩
    exact ULift.ext (JointlyMono₂.right_cancellation _ _ (congrArg ULift.down hp)
      (congrArg ULift.down ha))
  · rintro ⟨g : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ _⟩
      ⟨g' : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ _⟩ h
    let x := Spec.mapMulEquiv.symm g
    let y := Spec.mapMulEquiv.symm g'
    have hxy : Spec.mapMulEquiv x ≫ representedQuotientProjection H I e =
        Spec.mapMulEquiv y ≫ representedQuotientProjection H I e := by
      have hh : g ≫ representedQuotientProjection H I e =
          g' ≫ representedQuotientProjection H I e := congrArg ULift.down h
      simpa only [x, y, Spec.mapMulEquiv.apply_symm_apply] using hh
    obtain ⟨n, hn⟩ := (mapMulEquiv_comp_representedQuotientProjection_eq_iff H I e x y).1 hxy
    refine ⟨ULift.up (lift g (Spec.mapMulEquiv (S := quotient H I) n)), ?_, ?_⟩
    · exact ULift.ext (lift_fst _ _)
    · apply ULift.ext
      have hh : lift g (Spec.mapMulEquiv (S := quotient H I) n) ≫
          rightTranslationAlong ((Spec.map
            (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
            (Spec (CommRingCat.of R))) = g' := by
        have hg : g = Spec.mapMulEquiv x := (Spec.mapMulEquiv.apply_symm_apply _).symm
        rw [hg, lift_mapMulEquiv_comp_rightTranslationAlong, hn, mul_inv_cancel_left]
        exact Spec.mapMulEquiv.apply_symm_apply _
      exact hh

/-- The torsor isomorphism `G × N ≅ G ×_(G/N) G`, sending `(g,n)` to `(g,gn)`. -/
def representedQuotientTorsorIso :
    (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⊗
      (Spec (CommRingCat.of (quotient H I))).asOver (Spec (CommRingCat.of R)) ≅
      pullback (representedQuotientProjection H I e) (representedQuotientProjection H I e) :=
  (isPullback_representedQuotientTorsor H I e).isoPullback

/-- The first projection of the torsor isomorphism records the original group point. -/
@[reassoc (attr := simp)]
theorem representedQuotientTorsorIso_hom_fst :
    (representedQuotientTorsorIso H I e).hom ≫ pullback.fst _ _ = fst _ _ :=
  (isPullback_representedQuotientTorsor H I e).isoPullback_hom_fst

/-- The second projection of the torsor isomorphism is the right subgroup action. -/
@[reassoc (attr := simp)]
theorem representedQuotientTorsorIso_hom_snd :
    (representedQuotientTorsorIso H I e).hom ≫ pullback.snd _ _ =
      rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R))) :=
  (isPullback_representedQuotientTorsor H I e).isoPullback_hom_snd

/-- The inverse torsor isomorphism retains the first ambient group point. -/
@[reassoc (attr := simp)]
theorem representedQuotientTorsorIso_inv_fst :
    (representedQuotientTorsorIso H I e).inv ≫ fst _ _ = pullback.fst _ _ :=
  (isPullback_representedQuotientTorsor H I e).isoPullback_inv_fst

/-- Multiplying the coordinates of the inverse torsor isomorphism recovers the second
ambient group point. -/
@[reassoc]
theorem representedQuotientTorsorIso_inv_rightTranslationAlong :
    (representedQuotientTorsorIso H I e).inv ≫ rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R))) =
      pullback.snd _ _ :=
  (isPullback_representedQuotientTorsor H I e).isoPullback_inv_snd

end

end CommHopfAlgCat
