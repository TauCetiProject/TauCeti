/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.SourceTopology
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# Restricting étale sheaf pullback to affine sources

Affine base change commutes with the inclusion of the affine subsite. The dense-subsite
comparison equivalences therefore identify inverse image on affine étale objects with the
restriction of inverse image on the small étale site.

## References

* The Stacks Project, [Section 59.34](https://stacks.math.columbia.edu/tag/04I0), for small étale
  inverse image, and [Theorem 59.51.3](https://stacks.math.columbia.edu/tag/09YQ), for the use of
  affine étale sites in cohomological continuity.
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
variable (A : Type*) [Category* A]

variable [(X.affineEtaleSource.ι.sheafPushforwardContinuous A X.affineEtaleSourceTopology
  X.smallEtaleTopology).IsEquivalence]
variable [(Y.affineEtaleSource.ι.sheafPushforwardContinuous A Y.affineEtaleSourceTopology
  Y.smallEtaleTopology).IsEquivalence]

local notation "eX" => Functor.IsDenseSubsite.sheafEquiv X.affineEtaleSourceTopology
  X.smallEtaleTopology X.affineEtaleSource.ι A
local notation "eY" => Functor.IsDenseSubsite.sheafEquiv Y.affineEtaleSourceTopology
  Y.smallEtaleTopology Y.affineEtaleSource.ι A

local notation "q" => f.affineEtaleSourceBaseChange.sheafPushforwardContinuous A
  Y.affineEtaleSourceTopology X.affineEtaleSourceTopology

/-- The dense-subsite equivalences identify affine-source and small étale direct images. -/
noncomputable def affineEtaleSourceExtendPushforwardIso :
    q ⋙ (eY).functor ≅ (eX).functor ⋙ f.smallEtalePushforward A := by
  let EX := eX
  let EY := eY
  let p := f.smallEtalePushforward A
  letI := Functor.isContinuous_comp f.affineEtaleSourceBaseChange X.affineEtaleSource.ι
    Y.affineEtaleSourceTopology X.affineEtaleSourceTopology X.smallEtaleTopology
  have h : p ⋙ EY.inverse ≅ EX.inverse ⋙ q :=
    Functor.sheafPushforwardContinuousComp' f.affineEtaleSourceBaseChangeCompιIso.symm
      A Y.affineEtaleSourceTopology Y.smallEtaleTopology X.smallEtaleTopology ≪≫
      (Functor.sheafPushforwardContinuousComp _ _ A Y.affineEtaleSourceTopology
        X.affineEtaleSourceTopology X.smallEtaleTopology).symm
  exact (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight EX.unitIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft EX.functor ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight h.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft p EY.counitIso ≪≫ Functor.rightUnitor _)

/-- On sections over an affine-source étale `Y`-object `U`, `affineEtaleSourceExtendPushforwardIso`
is the dense-subsite comparison of `Y` at `U`, followed by that of `X` at the base change of `U`
and restriction along `affineEtaleSourceBaseChangeCompιIso`. -/
@[simp]
theorem affineEtaleSourceExtendPushforwardIso_hom_app_hom_app
    (G : Sheaf X.affineEtaleSourceTopology A) (U : Y.AffineEtaleSource) :
    ((f.affineEtaleSourceExtendPushforwardIso A).hom.app G).hom.app (op U.obj) =
      ((eY).unitIso.inv.app ((q).obj G)).hom.app (op U) ≫
        ((eX).unitIso.hom.app G).hom.app (op (f.affineEtaleSourceBaseChange.obj U)) ≫
          ((eX).functor.obj G).obj.map (f.affineEtaleSourceBaseChangeCompιIso.inv.app U).op := by
  -- Sections over `U.obj` are sections of the restriction to affine sources over `U`, where the
  -- triangle identity of the equivalence `eY` removes its unit and counit.
  have key {Q Q' : Sheaf Y.affineEtaleSourceTopology A} {P P' : Sheaf Y.smallEtaleTopology A}
      (a : Q ⟶ Q') (b : Q' ⟶ (eY).inverse.obj P) (c : P ⟶ P') :
      ((eY).functor.map a ≫ (eY).functor.map b ≫ (eY).counitIso.hom.app P ≫ c).hom.app
          (op U.obj) =
        ((eY).unitIso.inv.app Q ≫ a ≫ b ≫ (eY).inverse.map c).hom.app (op U) :=
    congr_arg (fun φ => φ.hom.app (op U))
      (by simp : (eY).inverse.map ((eY).functor.map a ≫ (eY).functor.map b ≫
        (eY).counitIso.hom.app P ≫ c) = _)
  simp only [affineEtaleSourceExtendPushforwardIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.leftUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_hom_app, Functor.comp_map, Category.id_comp]
  rw [key]
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, Functor.id_obj,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Functor.sheafPushforwardContinuous_map_hom_app, Functor.op_obj]
  -- The remaining restriction is `𝟙 ≫ _ ≫ 𝟙` only after unfolding, out of reach of `simp`.
  congr 2
  refine (Category.comp_id _).trans ?_
  refine (Category.id_comp _).trans ?_
  exact Category.comp_id _

/-- On sections over an affine-source étale `Y`-object `U`, the inverse of
`affineEtaleSourceExtendPushforwardIso` is restriction along `affineEtaleSourceBaseChangeCompιIso`,
followed by the dense-subsite comparisons of `X` and `Y`. -/
@[simp]
theorem affineEtaleSourceExtendPushforwardIso_inv_app_hom_app
    (G : Sheaf X.affineEtaleSourceTopology A) (U : Y.AffineEtaleSource) :
    ((f.affineEtaleSourceExtendPushforwardIso A).inv.app G).hom.app (op U.obj) =
      ((eX).functor.obj G).obj.map (f.affineEtaleSourceBaseChangeCompιIso.hom.app U).op ≫
        ((eX).unitIso.inv.app G).hom.app (op (f.affineEtaleSourceBaseChange.obj U)) ≫
          ((eY).unitIso.hom.app ((q).obj G)).hom.app (op U) := by
  -- Invert the section of the `hom` component computed above, one factor at a time.
  refine Iso.inv_ext (f := (sheafToPresheaf _ A ⋙
    (CategoryTheory.evaluation _ A).obj (op U.obj)).mapIso
      ((f.affineEtaleSourceExtendPushforwardIso A).app G)) ?_
  -- The `hom` of this evaluated isomorphism is the section of the `hom` component.
  dsimp only [Functor.mapIso_hom, Functor.comp_map, ObjectProperty.ι_map, evaluation_obj_map,
    Iso.app_hom]
  have hY : ((eY).unitIso.inv.app ((q).obj G)).hom.app (op U) ≫
      ((eY).unitIso.hom.app ((q).obj G)).hom.app (op U) = 𝟙 _ := by
    simp [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom]
  have hX : ((eX).unitIso.hom.app G).hom.app (op (f.affineEtaleSourceBaseChange.obj U)) ≫
      ((eX).unitIso.inv.app G).hom.app (op (f.affineEtaleSourceBaseChange.obj U)) = 𝟙 _ := by
    simp [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom]
  have hm : ((eX).functor.obj G).obj.map (f.affineEtaleSourceBaseChangeCompιIso.inv.app U).op ≫
      ((eX).functor.obj G).obj.map (f.affineEtaleSourceBaseChangeCompιIso.hom.app U).op = 𝟙 _ := by
    simp [← Functor.map_comp, ← op_comp]
  have cancel {P₀ P₁ P₂ P₃ : A} (x : P₀ ⟶ P₁) (x' : P₁ ⟶ P₀) (y : P₁ ⟶ P₂) (y' : P₂ ⟶ P₁)
      (z : P₂ ⟶ P₃) (z' : P₃ ⟶ P₂) (hx : x ≫ x' = 𝟙 _) (hy : y ≫ y' = 𝟙 _) (hz : z ≫ z' = 𝟙 _) :
      (x ≫ y ≫ z) ≫ z' ≫ y' ≫ x' = 𝟙 _ := by
    simp [reassoc_of% hz, reassoc_of% hy, hx]
  exact (congrArg (· ≫ _) (f.affineEtaleSourceExtendPushforwardIso_hom_app_hom_app A G U)).trans
    (cancel _ _ _ _ _ _ hY hX hm)

variable [(f.affineEtaleSourceBaseChange.sheafPushforwardContinuous A
  Y.affineEtaleSourceTopology X.affineEtaleSourceTopology).IsRightAdjoint]
variable [(f.smallEtalePushforward A).IsRightAdjoint]

/-- Restricting to affine sources and then taking affine-source inverse image is left adjoint to
affine-source direct image followed by the dense-subsite extension, identified through
`affineEtaleSourceExtendPushforwardIso` with extension followed by small étale direct image. -/
noncomputable def affineEtaleSourceRestrictPullbackAdjunction :
    Y.affineEtaleSource.ι.sheafPushforwardContinuous A Y.affineEtaleSourceTopology
      Y.smallEtaleTopology ⋙
        f.affineEtaleSourceBaseChange.sheafPullback A Y.affineEtaleSourceTopology
          X.affineEtaleSourceTopology ⊣
    (eX).functor ⋙ f.smallEtalePushforward A :=
  ((eY).symm.toAdjunction.comp
    (f.affineEtaleSourceBaseChange.sheafAdjunctionContinuous A _ _)).ofNatIsoRight
    (f.affineEtaleSourceExtendPushforwardIso A)

omit [(f.smallEtalePushforward A).IsRightAdjoint] in
/-- The unit of `affineEtaleSourceRestrictPullbackAdjunction` at a small étale sheaf `F` is the
inverse counit of the dense-subsite equivalence of `Y`, the extension of the unit of affine-source
inverse image, and `affineEtaleSourceExtendPushforwardIso`. -/
@[simp]
theorem affineEtaleSourceRestrictPullbackAdjunction_unit_app (F : Sheaf Y.smallEtaleTopology A) :
    (f.affineEtaleSourceRestrictPullbackAdjunction A).unit.app F =
      (eY).counitInv.app F ≫
        (eY).functor.map ((f.affineEtaleSourceBaseChange.sheafAdjunctionContinuous A
          Y.affineEtaleSourceTopology X.affineEtaleSourceTopology).unit.app ((eY).inverse.obj F)) ≫
          (f.affineEtaleSourceExtendPushforwardIso A).hom.app
            ((f.affineEtaleSourceBaseChange.sheafPullback A Y.affineEtaleSourceTopology
              X.affineEtaleSourceTopology).obj ((eY).inverse.obj F)) := by
  simp only [affineEtaleSourceRestrictPullbackAdjunction, Adjunction.ofNatIsoRight_unit,
    NatTrans.comp_app, Adjunction.comp_unit_app, Functor.whiskerLeft_app, Category.assoc,
    Equivalence.toAdjunction_unit, Equivalence.symm_unit, Equivalence.symm_inverse,
    Equivalence.symm_functor, Functor.comp_obj]
  -- Both sides now agree up to reducible unfolding of their implicit intermediate objects.
  with_reducible rfl

omit [(f.smallEtalePushforward A).IsRightAdjoint] in
/-- The counit of `affineEtaleSourceRestrictPullbackAdjunction` at an affine-source sheaf `G` is
inverse image of the inverse of `affineEtaleSourceExtendPushforwardIso` and of the inverse unit of
the dense-subsite equivalence of `Y`, followed by the counit of affine-source inverse image. -/
@[simp]
theorem affineEtaleSourceRestrictPullbackAdjunction_counit_app
    (G : Sheaf X.affineEtaleSourceTopology A) :
    (f.affineEtaleSourceRestrictPullbackAdjunction A).counit.app G =
      (f.affineEtaleSourceBaseChange.sheafPullback A Y.affineEtaleSourceTopology
          X.affineEtaleSourceTopology).map ((eY).inverse.map
            ((f.affineEtaleSourceExtendPushforwardIso A).inv.app G) ≫
              (eY).unitInv.app ((q).obj G)) ≫
        (f.affineEtaleSourceBaseChange.sheafAdjunctionContinuous A
          Y.affineEtaleSourceTopology X.affineEtaleSourceTopology).counit.app G := by
  simp only [affineEtaleSourceRestrictPullbackAdjunction, Adjunction.ofNatIsoRight_counit,
    NatTrans.comp_app, Adjunction.comp_counit_app, Functor.whiskerRight_app,
    Functor.map_comp_assoc, Functor.comp_map, Equivalence.toAdjunction_counit,
    Equivalence.symm_counit, Equivalence.symm_functor, Functor.comp_obj]
  -- Both sides now agree up to reducible unfolding of their implicit intermediate objects.
  with_reducible rfl

/-- Small étale inverse image followed by restriction to affine sources is left adjoint to the
dense-subsite extension followed by small étale direct image. -/
noncomputable def smallEtalePullbackRestrictAdjunction :
    f.smallEtalePullback A ⋙ X.affineEtaleSource.ι.sheafPushforwardContinuous A
      X.affineEtaleSourceTopology X.smallEtaleTopology ⊣
    (eX).functor ⋙ f.smallEtalePushforward A :=
  (f.smallEtaleAdjunction A).comp (eX).symm.toAdjunction

omit [IsAffineHom f] [(Y.affineEtaleSource.ι.sheafPushforwardContinuous A
  Y.affineEtaleSourceTopology Y.smallEtaleTopology).IsEquivalence]
  [(f.affineEtaleSourceBaseChange.sheafPushforwardContinuous A Y.affineEtaleSourceTopology
    X.affineEtaleSourceTopology).IsRightAdjoint] in
/-- The unit of `smallEtalePullbackRestrictAdjunction` at a small étale sheaf `F` is the unit of
small étale inverse image followed by direct image of the inverse counit of the dense-subsite
equivalence of `X`. -/
@[simp]
theorem smallEtalePullbackRestrictAdjunction_unit_app (F : Sheaf Y.smallEtaleTopology A) :
    (f.smallEtalePullbackRestrictAdjunction A).unit.app F =
      (f.smallEtaleAdjunction A).unit.app F ≫
        (f.smallEtalePushforward A).map ((eX).counitInv.app ((f.smallEtalePullback A).obj F)) :=
  Adjunction.comp_unit_app _ _ F

omit [IsAffineHom f] [(Y.affineEtaleSource.ι.sheafPushforwardContinuous A
  Y.affineEtaleSourceTopology Y.smallEtaleTopology).IsEquivalence]
  [(f.affineEtaleSourceBaseChange.sheafPushforwardContinuous A Y.affineEtaleSourceTopology
    X.affineEtaleSourceTopology).IsRightAdjoint] in
/-- The counit of `smallEtalePullbackRestrictAdjunction` at an affine-source sheaf `G` is the
restriction of the counit of small étale inverse image, followed by the inverse unit of the
dense-subsite equivalence of `X`. -/
@[simp]
theorem smallEtalePullbackRestrictAdjunction_counit_app
    (G : Sheaf X.affineEtaleSourceTopology A) :
    (f.smallEtalePullbackRestrictAdjunction A).counit.app G =
      (eX).inverse.map ((f.smallEtaleAdjunction A).counit.app ((eX).functor.obj G)) ≫
        (eX).unitInv.app G :=
  Adjunction.comp_counit_app _ _ G

/-- The square of small étale and affine-source sheaf inverse images commutes up to
a natural isomorphism for an affine morphism. -/
noncomputable def affineEtaleSourceRestrictPullbackIso :
    Y.affineEtaleSource.ι.sheafPushforwardContinuous A Y.affineEtaleSourceTopology
      Y.smallEtaleTopology ⋙
        f.affineEtaleSourceBaseChange.sheafPullback A Y.affineEtaleSourceTopology
          X.affineEtaleSourceTopology ≅
    f.smallEtalePullback A ⋙ X.affineEtaleSource.ι.sheafPushforwardContinuous A
      X.affineEtaleSourceTopology X.smallEtaleTopology :=
  (f.affineEtaleSourceRestrictPullbackAdjunction A).leftAdjointUniq
    (f.smallEtalePullbackRestrictAdjunction A)

/-- Under adjunction, the inverse-image comparison is the unit of the small étale
inverse image followed by restriction to affine sources. -/
theorem affineEtaleSourceRestrictPullbackIso_homEquiv
    (F : Sheaf Y.smallEtaleTopology A) :
    (f.affineEtaleSourceRestrictPullbackAdjunction A).homEquiv _ _
        ((f.affineEtaleSourceRestrictPullbackIso A).hom.app F) =
      (f.smallEtalePullbackRestrictAdjunction A).unit.app F :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ F

end AlgebraicGeometry.Scheme.Hom
