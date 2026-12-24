/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Projection
public import TauCeti.CategoryTheory.CosetPresheaf
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# The fppf quotient projection as a torsor

Let `H` be a commutative Hopf algebra over a commutative ring `R`, and let `I` be a normal Hopf
ideal. The quotient Hopf algebra `H / I` represents the closed normal subgroup `V(I)` of the
affine group represented by `H`. This file proves the kernel-pair formulation of the statement
that

```text
G ⟶ G / V(I)
```

is a `V(I)`-torsor: the square

```text
G × V(I)  --(g,n) ↦ g-->    G
    |                         |
 (g,n) ↦ gn               | quotient
    |                         |
    v                         v
    G          --quotient-->  G / V(I)
```

is a pullback. It is first proved for the pointwise quotient presheaf. Applying fppf
sheafification and its canonical finite-product comparison gives the corresponding pullback square
on the product of the fppf sheaves.

No representability of `G / V(I)` is asserted.

## Main declarations

* `TauCeti.CommHopfAlgCat.isPullback_pointwiseQuotientTorsor`: the pointwise quotient has the
  expected torsor kernel pair.
* `TauCeti.CommHopfAlgCat.isPullback_fppfQuotientTorsor`: the same square after fppf
  sheafification.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 5.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 14.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory ConcreteCategory Opposite
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R]

/-- The inclusion of subgroup points into ambient points, used to define the torsor action. -/
private noncomputable def quotientSubgroupPointsPresheafGrpInclusion
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    pointsPresheafGrp (quotient H I) ⟶ pointsPresheafGrp H :=
  Functor.toGrpObjectMap <| Functor.whiskerRight
    (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
      (CommHopfAlgCat.Hom.mapPointsFunctor (mkQuotient H I)))
    GrpCat.uliftFunctor.{u + 1, u}

/-- The action map in the pointwise torsor square, `(g, n) ↦ gn`. -/
noncomputable def pointwiseQuotientTorsorAction
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    (pointsPresheafGrp H).X ⊗ (pointsPresheafGrp (quotient H I)).X ⟶
      (pointsPresheafGrp H).X :=
  CartesianMonoidalCategory.fst _ _ *
    (CartesianMonoidalCategory.snd _ _ ≫
      (quotientSubgroupPointsPresheafGrpInclusion H I).hom.hom)

@[simp]
theorem pointwiseQuotientTorsorAction_app
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H)
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    (pointwiseQuotientTorsorAction H I).app A =
      (↾fun p : ULift (HopfAlgebra.points (R := R) (H := H) A.unop.unop) ×
        ULift (HopfAlgebra.points (R := R) (H := quotient H I) A.unop.unop) =>
          ULift.up (p.1.down * quotientPointsHom H I A.unop.unop p.2.down)) := by
  -- Reduce the cartesian lift, group-object multiplication, whiskering, and `ULift` wrappers;
  -- these constructions expose no single application lemma for the resulting composite.
  rfl

/-- The action map `(g, n) ↦ gn` is right multiplication by the points of the closed subgroup. -/
theorem pointwiseQuotientTorsorAction_eq_mulRight
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    pointwiseQuotientTorsorAction H I =
      CategoryTheory.cosetPresheaf.mulRight.{u + 1}
        (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
          (CommHopfAlgCat.Hom.mapPointsFunctor (mkQuotient H I))) := by
  ext A ⟨⟨g⟩, ⟨n⟩⟩
  rw [pointwiseQuotientTorsorAction_app, quotientPointsHom]
  -- The left side is now `ULift.up (g * φ n)`, where `φ` is the map of points induced by
  -- `mkQuotient H I` at `A.unop.unop`. This is by definition the component at `A` of the
  -- whiskered map, which `mulRight_app` uses.
  exact (CategoryTheory.cosetPresheaf.mulRight_app
    (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
      (CommHopfAlgCat.Hom.mapPointsFunctor (mkQuotient H I))) A g n).symm

/-- The pointwise quotient projection has the expected torsor kernel pair: two ambient points
have the same quotient class exactly when they differ by a unique point of the closed subgroup
represented by `H / I`. -/
theorem isPullback_pointwiseQuotientTorsor
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) (hI : I.IsNormal) :
    IsPullback
      (CartesianMonoidalCategory.fst _ _)
      (pointwiseQuotientTorsorAction H I)
      (pointwiseQuotientPresheafGrpProjection H I hI).hom.hom
      (pointwiseQuotientPresheafGrpProjection H I hI).hom.hom := by
  let q : (pointsPresheafGrp H).X ⟶
      pointwiseQuotientPresheaf H I hI ⋙ GrpCat.uliftFunctor.{u + 1, u} ⋙
        forget GrpCat.{u + 1} :=
    eqToHom (pointsPresheafGrp_X_eq H) ≫
      Functor.whiskerRight
        (Functor.whiskerRight (pointwiseQuotientPresheafProjection H I hI)
          GrpCat.uliftFunctor.{u + 1, u}) (forget GrpCat.{u + 1})
  have hq : IsPullback
      (CartesianMonoidalCategory.fst _ _)
      (pointwiseQuotientTorsorAction H I) q q := by
    -- The projection to the pointwise quotient identifies the points in the same coset.
    rw [pointwiseQuotientTorsorAction_eq_mulRight]
    refine CategoryTheory.cosetPresheaf.isPullback_fst_mulRight
      (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
        (CommHopfAlgCat.Hom.mapPointsFunctor (mkQuotient H I)))
      (fun A ↦ quotientPointsHom_injective H I A.unop.unop) q fun A g g' ↦ ?_
    -- At `A`, the transport `eqToHom` in `q` is between types that reduce to the same lift of the
    -- points of `H`, so it is the identity by definition. The component at `A` of the whiskered
    -- projection is by definition the component of `pointwiseQuotientProjection` at `A.unop.unop`.
    have hqA (x : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
        q.app A (ULift.up x) =
          ULift.up ((pointwiseQuotientProjection H I hI).app A.unop.unop x) :=
      pointwiseQuotientPresheafProjection_ulift_app_apply H I hI A (ULift.up x)
    -- `rw [hqA]` does not match: the lifted points in the goal have the type used by `mulRight`,
    -- which agrees with the type of sections of `(pointsPresheafGrp H).X` only by unfolding.
    refine (Eq.congr (hqA g) (hqA g')).trans (ULift.up_injective.eq_iff.trans ?_)
    exact pointwiseQuotientProjection_app_eq_iff H I hI A.unop.unop g g'
  rw [pointwiseQuotientPresheafGrpProjection_hom_hom]
  apply hq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (eqToIso (pointwiseQuotientPresheafGrp_X_eq H I hI).symm)
  all_goals rfl

/-- The definitional identification between sheafifying the pointwise group object and the
canonical fppf group object. -/
private noncomputable def pointsFppfGroupObjectMapIso
    (H : _root_.CommHopfAlgCat.{u} R) :
    let F := presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))
    let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
    F.mapGrp.obj (pointsPresheafGrp H) ≅ pointsFppfGroupObject H :=
  Iso.refl _

/-- The carrier-level identification induced by `pointsFppfGroupObjectMapIso`. -/
private noncomputable def pointsFppfGroupObjectCarrierIso
    (H : _root_.CommHopfAlgCat.{u} R) :
    (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).obj
        (pointsPresheafGrp H).X ≅ (pointsFppfGroupObject H).X := by
  let _ : (presheafToSheaf
      (CommAlgCat.fppfTopology R) (Type (u + 1))).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  exact (Grp.forget _).mapIso (pointsFppfGroupObjectMapIso H)

private theorem pointsFppfGroupObjectCarrierIso_hom
    (H : _root_.CommHopfAlgCat.{u} R) :
    (pointsFppfGroupObjectCarrierIso H).hom =
      eqToHom (pointsFppfGroupObject_X_eq H).symm :=
  (rfl)

/-- The canonical comparison from the product of the two fppf sheaves to the sheafification of
their pointwise product. This is the inverse of the product comparison supplied by the left
exactness of fppf sheafification, after identifying the two sheafified factors with the carriers of
their fppf group objects. -/
noncomputable def fppfQuotientTorsorProductIso
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    (pointsFppfGroupObject H).X ⊗ (pointsFppfGroupObject (quotient H I)).X ≅
      (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).obj
        ((pointsPresheafGrp H).X ⊗ (pointsPresheafGrp (quotient H I)).X) :=
  tensorIso
      (pointsFppfGroupObjectCarrierIso H).symm
      (pointsFppfGroupObjectCarrierIso (quotient H I)).symm ≪≫
    (CartesianMonoidalCategory.prodComparisonIso
      (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1)))
      (pointsPresheafGrp H).X (pointsPresheafGrp (quotient H I)).X).symm

/-- The inclusion of the closed subgroup represented by `H / I` into the ambient fppf group. -/
noncomputable def quotientSubgroupPointsFppfGrpInclusion
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    pointsFppfGroupObject (quotient H I) ⟶ pointsFppfGroupObject H := by
  let _ : (presheafToSheaf
      (CommAlgCat.fppfTopology R) (Type (u + 1))).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  exact (presheafToSheaf
    (CommAlgCat.fppfTopology R) (Type (u + 1))).mapGrp.map
      (quotientSubgroupPointsPresheafGrpInclusion H I)

/-- The action map in the sheafified torsor square, defined on the product of the ambient and
subgroup fppf sheaves. -/
noncomputable def fppfQuotientTorsorAction
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    (pointsFppfGroupObject H).X ⊗ (pointsFppfGroupObject (quotient H I)).X ⟶
      (pointsFppfGroupObject H).X :=
  CartesianMonoidalCategory.fst _ _ *
    (CartesianMonoidalCategory.snd _ _ ≫
      (quotientSubgroupPointsFppfGrpInclusion H I).hom.hom)

end TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R]

/-- The quotient torsor action is translation along the subgroup inclusion: it multiplies an
ambient point by a subgroup point. -/
theorem fppfQuotientTorsorAction_eq_rightTranslationAlong
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    fppfQuotientTorsorAction H I =
      rightTranslationAlong (quotientSubgroupPointsFppfGrpInclusion H I).hom.hom :=
  (rightTranslationAlong_def _).symm

/-- Sheafification identifies the first projection of the pointwise torsor product
with the first projection of the product of fppf point sheaves. -/
@[reassoc (attr := simp)]
theorem sheafify_pointwiseQuotientTorsorFst
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    (fppfQuotientTorsorProductIso H I).hom ≫
        (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).map
          (CartesianMonoidalCategory.fst
            (pointsPresheafGrp H).X (pointsPresheafGrp (quotient H I)).X) ≫
      eqToHom (pointsFppfGroupObject_X_eq H).symm =
        CartesianMonoidalCategory.fst _ _ := by
  let F := presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))
  let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  -- Unfold the product and carrier comparison isomorphisms so that the stable monoidal
  -- comparison lemmas below apply; there is no lemma for their packaged composite.
  change ((pointsFppfGroupObjectCarrierIso H).inv ⊗ₘ
        (pointsFppfGroupObjectCarrierIso (quotient H I)).inv) ≫
      (CartesianMonoidalCategory.prodComparisonIso F
        (pointsPresheafGrp H).X (pointsPresheafGrp (quotient H I)).X).inv ≫
      F.map (CartesianMonoidalCategory.fst
        (pointsPresheafGrp H).X (pointsPresheafGrp (quotient H I)).X) ≫
      (pointsFppfGroupObjectCarrierIso H).hom =
    CartesianMonoidalCategory.fst _ _
  rw [← Functor.Monoidal.μ_of_cartesianMonoidalCategory,
    Functor.Monoidal.μ_fst_assoc, CartesianMonoidalCategory.tensorHom_fst_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Sheafification identifies multiplication by subgroup points with the action
on the product of fppf point sheaves. -/
@[reassoc (attr := simp)]
theorem sheafify_pointwiseQuotientTorsorAction
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    (fppfQuotientTorsorProductIso H I).hom ≫
        (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).map
          (pointwiseQuotientTorsorAction H I) ≫
      eqToHom (pointsFppfGroupObject_X_eq H).symm =
        fppfQuotientTorsorAction H I := by
  let F := presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))
  let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let _ : IsMonHom (pointsFppfGroupObjectCarrierIso H).hom := by
    -- The carrier isomorphism is obtained by forgetting a group-object isomorphism, so its
    -- monoid-hom instance is exposed only after reducing to that underlying morphism.
    change IsMonHom (pointsFppfGroupObjectMapIso H).hom.hom.hom
    infer_instance
  -- Expose the two action definitions; the subsequent group-object lemmas reason about their
  -- multiplication composites, not the named wrappers themselves.
  change (fppfQuotientTorsorProductIso H I).hom ≫
        F.map (CartesianMonoidalCategory.fst _ _ *
          (CartesianMonoidalCategory.snd _ _ ≫
            (quotientSubgroupPointsPresheafGrpInclusion H I).hom.hom)) ≫
        (pointsFppfGroupObjectCarrierIso H).hom =
      CartesianMonoidalCategory.fst _ _ *
        (CartesianMonoidalCategory.snd _ _ ≫
          (quotientSubgroupPointsFppfGrpInclusion H I).hom.hom)
  rw [Functor.map_mul, MonObj.mul_comp, MonObj.comp_mul]
  congr 1
  · exact sheafify_pointwiseQuotientTorsorFst H I
  · -- Unfold the product comparison and sheafified subgroup inclusion to expose the
    -- second projection; no public lemma identifies this entire composite at once.
    change ((pointsFppfGroupObjectCarrierIso H).inv ⊗ₘ
          (pointsFppfGroupObjectCarrierIso (quotient H I)).inv) ≫
        (CartesianMonoidalCategory.prodComparisonIso F
          (pointsPresheafGrp H).X (pointsPresheafGrp (quotient H I)).X).inv ≫
        F.map (CartesianMonoidalCategory.snd _ _ ≫
          (quotientSubgroupPointsPresheafGrpInclusion H I).hom.hom) ≫
        (pointsFppfGroupObjectCarrierIso H).hom =
      CartesianMonoidalCategory.snd _ _ ≫
        (quotientSubgroupPointsFppfGrpInclusion H I).hom.hom
    rw [← Functor.Monoidal.μ_of_cartesianMonoidalCategory, Functor.map_comp]
    simp only [Category.assoc]
    rw [Functor.Monoidal.μ_snd_assoc,
      CartesianMonoidalCategory.tensorHom_snd_assoc]
    rfl

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R]

/-- The kernel pair of the fppf quotient projection `G ⟶ G / V(I)` is `G × V(I)` via
`(g,n) ↦ (g,gn)`. Together with
`isLocallySurjective_fppfQuotientProjection`, this gives the two torsor conditions. -/
theorem isPullback_fppfQuotientTorsor
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) (hI : I.IsNormal) :
    IsPullback
      (CartesianMonoidalCategory.fst _ _)
      (fppfQuotientTorsorAction H I)
      (fppfQuotientProjection H I hI).hom.hom
      (fppfQuotientProjection H I hI).hom.hom := by
  let F := presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))
  let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  have h := (isPullback_pointwiseQuotientTorsor H I hI).map F
  apply h.of_iso (fppfQuotientTorsorProductIso H I).symm
    (pointsFppfGroupObjectCarrierIso H)
    (pointsFppfGroupObjectCarrierIso H)
    (eqToIso (fppfQuotientSheaf_X_eq H I hI).symm)
  · apply (cancel_epi (fppfQuotientTorsorProductIso H I).hom).1
    simpa only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc,
      pointsFppfGroupObjectCarrierIso_hom] using
      _root_.CommHopfAlgCat.sheafify_pointwiseQuotientTorsorFst H I
  · apply (cancel_epi (fppfQuotientTorsorProductIso H I).hom).1
    simpa only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc,
      pointsFppfGroupObjectCarrierIso_hom] using
      _root_.CommHopfAlgCat.sheafify_pointwiseQuotientTorsorAction H I
  · rw [fppfQuotientProjection_hom]
    rfl
  · rw [fppfQuotientProjection_hom]
    rfl

end TauCeti.CommHopfAlgCat
