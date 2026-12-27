/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Presentation.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal

/-!
# The free pivotal monoidal category on a duality signature

Adjoin a forward and an inverse pivotal coupon at each formal rigid object. The rigid
presentation then imposes inverse, naturality, and monoidality equations, producing a
pivotal category with the original formal objects. Naturality ranges over every arrow
of the enlarged free rigid category, so it includes composites involving the new coupons
as well as cups, caps and the original coupons.

This is the algebraic presentation by a monoidal trivialization of the double right
dual, as in Selinger, *A survey of graphical languages for monoidal categories*, §4.2.
It uses `DualitySignature.PresentedRigid` for the quotient and
`PivotalCategory` for the descended structure.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u v u' v'

namespace TauCeti.DualitySignature

variable (S : DualitySignature.{u, v})

/-- The rigid signature obtained by adjoining a forward and inverse pivotal coupon for every
formal object. The original coupons retain their formal source and target. -/
abbrev withPivotalCoupons : DualitySignature.{u, max u v} where
  Obj := S.Obj
  Coupon := S.Coupon ⊕ (RigidObject S.Obj ⊕ RigidObject S.Obj)
  src
    | .inl g => S.src g
    | .inr (.inl X) => X
    | .inr (.inr X) => X.rightDual.rightDual
  tgt
    | .inl g => S.tgt g
    | .inr (.inl X) => X.rightDual.rightDual
    | .inr (.inr X) => X

namespace FreePivotal

variable {S}

/-- The forward pivotal coupon before imposing the pivotal equations. -/
def homCoupon (X : S.withPivotalCoupons.FreeRigid) :
    X ⟶ (Xᘁ : S.withPivotalCoupons.FreeRigid)ᘁ :=
  FreeRigid.coupon (S := S.withPivotalCoupons) (Sum.inr (Sum.inl X.as))

/-- The inverse pivotal coupon before imposing the pivotal equations. -/
def invCoupon (X : S.withPivotalCoupons.FreeRigid) :
    (Xᘁ : S.withPivotalCoupons.FreeRigid)ᘁ ⟶ X :=
  FreeRigid.coupon (S := S.withPivotalCoupons) (Sum.inr (Sum.inr X.as))

/-- The pivotal equations on the enlarged rigid signature. The original coupons have no
equations beyond those required by the pivotal structure. -/
inductive Relations : HomRel S.withPivotalCoupons.FreeRigid
  | hom_inv (X : S.withPivotalCoupons.FreeRigid) :
      Relations (homCoupon X ≫ invCoupon X) (𝟙 X)
  | inv_hom (X : S.withPivotalCoupons.FreeRigid) :
      Relations (invCoupon X ≫ homCoupon X) (𝟙 (Xᘁ : S.withPivotalCoupons.FreeRigid)ᘁ)
  | naturality {X Y : S.withPivotalCoupons.FreeRigid} (f : X ⟶ Y) :
      Relations (f ≫ homCoupon Y)
        (homCoupon X ≫ (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid).map f)
  | unit :
      Relations (homCoupon (𝟙_ S.withPivotalCoupons.FreeRigid))
        (ε (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid))
  | tensor (X Y : S.withPivotalCoupons.FreeRigid) :
      Relations (homCoupon (X ⊗ Y))
        ((homCoupon X ⊗ₘ homCoupon Y) ≫
          μ (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid) X Y)

end FreePivotal

/-- The free algebraic pivotal category on a duality signature, with formal rigid objects and
the rigid signature with pivotal coupons subject to `FreePivotal.Relations`. -/
abbrev FreePivotal : Type u :=
  S.withPivotalCoupons.PresentedRigid (TauCeti.DualitySignature.FreePivotal.Relations (S := S))

namespace FreePivotal

variable {S}

/-- The projection from the enlarged free rigid category to the pivotal presentation. -/
abbrev quotientFunctor : S.withPivotalCoupons.FreeRigid ⥤ S.FreePivotal :=
  PresentedRigid.quotientFunctor Relations

/-- A generating object of the pivotal presentation. -/
abbrev of (a : S.Obj) : S.FreePivotal :=
  quotientFunctor.obj (FreeRigid.of a)

/-- An original generating coupon, with its formal source and target in the pivotal
presentation. -/
def coupon (g : S.Coupon) :
    (quotientFunctor.obj ⟨S.src g⟩ : S.FreePivotal) ⟶ quotientFunctor.obj ⟨S.tgt g⟩ :=
  quotientFunctor.map (FreeRigid.coupon (S := S.withPivotalCoupons) (Sum.inl g))

private noncomputable def component (X : S.FreePivotal) : X ≅ (Xᘁ : S.FreePivotal)ᘁ where
  hom := quotientFunctor.map (homCoupon X.as)
  inv := quotientFunctor.map (invCoupon X.as)
  hom_inv_id := (quotientFunctor.map_comp _ _).symm.trans
    (PresentedRigid.sound (Relations.hom_inv X.as))
  inv_hom_id := (quotientFunctor.map_comp _ _).symm.trans
    (PresentedRigid.sound (Relations.inv_hom X.as))

private noncomputable def presentedIso :
    𝟭 S.FreePivotal ≅ doubleRightDualFunctor S.FreePivotal :=
  NatIso.ofComponents component (by
    intro X Y f
    obtain ⟨f, rfl⟩ := (quotientFunctor (S := S)).map_surjective f
    refine (quotientFunctor.map_comp _ _).symm.trans ?_
    refine (PresentedRigid.sound (Relations.naturality f)).trans ?_
    simp only [doubleRightDualFunctor_map,
      CategoryTheory.Quotient.rightAdjointMate_map, Functor.map_comp]
    rfl)

private theorem presentedIso_isMonoidal :
    NatTrans.IsMonoidal (presentedIso (S := S)).hom where
  unit := by
    simp only [Functor.LaxMonoidal.id_ε, Category.id_comp]
    exact (PresentedRigid.sound (Relations.unit (S := S))).trans
      (CategoryTheory.Quotient.doubleRightDualFunctor_ε_eq_map
        (r := HomRel.MonoidalClosure Relations)).symm
  tensor X Y := by
    simp only [Functor.LaxMonoidal.id_μ, Category.id_comp]
    refine (PresentedRigid.sound (Relations.tensor X.as Y.as)).trans
      ((quotientFunctor.map_comp _ _).trans ?_)
    exact congrArg₂ (· ≫ ·) (CategoryTheory.Quotient.map_tensorHom_map _ _).symm
      (CategoryTheory.Quotient.doubleRightDualFunctor_μ_obj X.as Y.as).symm

/-- The quotient classes of the adjoined pivotal coupons give the pivotal structure. -/
@[no_expose]
noncomputable instance : PivotalCategory S.FreePivotal :=
  ⟨presentedIso, presentedIso_isMonoidal⟩

/-- The forward pivotal coupon is the component of the pivotal isomorphism in the quotient. -/
@[simp]
theorem quotientFunctor_map_homCoupon (X : S.withPivotalCoupons.FreeRigid) :
    quotientFunctor.map (homCoupon X) = (pivotalIsoApp (quotientFunctor.obj X)).hom := by
  rw [← TauCeti.pivotalIso_hom_app]
  rfl

/-- The inverse pivotal coupon is the inverse component of the pivotal isomorphism. -/
@[simp]
theorem quotientFunctor_map_invCoupon (X : S.withPivotalCoupons.FreeRigid) :
    quotientFunctor.map (invCoupon X) = (pivotalIsoApp (quotientFunctor.obj X)).inv := by
  rw [← TauCeti.pivotalIso_inv_app]
  rfl

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
  [PivotalCategory D] (fo : S.Obj → D)
  (fc : ∀ g : S.Coupon, RigidObject.eval fo (S.src g) ⟶ RigidObject.eval fo (S.tgt g))

private noncomputable def interpretCoupon : (g : S.withPivotalCoupons.Coupon) →
    RigidObject.eval fo (S.withPivotalCoupons.src g) ⟶
      RigidObject.eval fo (S.withPivotalCoupons.tgt g)
  | .inl g => fc g
  | .inr (.inl X) => (pivotalIsoApp (RigidObject.eval fo X)).hom
  | .inr (.inr X) => (pivotalIsoApp (RigidObject.eval fo X)).inv

private noncomputable abbrev rigidLift : S.withPivotalCoupons.FreeRigid ⥤ D :=
  FreeRigid.lift (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)

private theorem rigidLift_map_homCoupon (X : S.withPivotalCoupons.FreeRigid) :
    (rigidLift fo fc).map (homCoupon X) = (pivotalIsoApp ((rigidLift fo fc).obj X)).hom :=
  FreeRigid.lift_map_coupon ..

private theorem rigidLift_map_invCoupon (X : S.withPivotalCoupons.FreeRigid) :
    (rigidLift fo fc).map (invCoupon X) = (pivotalIsoApp ((rigidLift fo fc).obj X)).inv :=
  FreeRigid.lift_map_coupon ..

private theorem rigidLift_mapDoubleRightDualIso_hom (X : S.withPivotalCoupons.FreeRigid) :
    ((rigidLift fo fc).mapDoubleRightDualIso X).hom = 𝟙 _ := by
  simp only [Functor.mapDoubleRightDualIso_hom, FreeRigid.lift_mapRightDualIso,
    Iso.refl_hom, Iso.refl_inv]
  exact (congrArg (𝟙 _ ≫ ·) rightAdjointMate_id).trans (Category.id_comp _)

private theorem rigidLift_map_tensor_relation (X Y : S.withPivotalCoupons.FreeRigid) :
    (rigidLift fo fc).map (homCoupon (X ⊗ Y)) =
      (rigidLift fo fc).map ((homCoupon X ⊗ₘ homCoupon Y) ≫
        μ (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid) X Y) := by
  let F := rigidLift fo fc
  have ht := F.mapDoubleRightDualIso_tensor X Y
  simp only [F, FreeRigid.lift_μ, rigidLift_mapDoubleRightDualIso_hom] at ht
  -- Reduce the image of the formal tensor and bidual before cancelling identities.
  let DX := (doubleRightDualFunctor D).obj (F.obj X)
  let DY := (doubleRightDualFunctor D).obj (F.obj Y)
  change 𝟙 (DX ⊗ DY) ≫
    F.map (μ (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid) X Y) ≫ 𝟙 _ =
    (𝟙 DX ⊗ₘ 𝟙 DY) ≫
      μ (doubleRightDualFunctor D) (F.obj X) (F.obj Y) ≫
        (doubleRightDualFunctor D).map (𝟙 (F.obj X ⊗ F.obj Y)) at ht
  have hm : F.map (μ (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid) X Y) =
      μ (doubleRightDualFunctor D) (F.obj X) (F.obj Y) :=
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm).trans (ht.trans
      ((congrArg₂ (· ≫ ·) (MonoidalCategory.id_tensorHom_id _ _)
        (congrArg (_ ≫ ·) ((doubleRightDualFunctor D).map_id _))).trans
        ((Category.id_comp _).trans (Category.comp_id _))))
  refine (rigidLift_map_homCoupon fo fc _).trans
    ((pivotalIsoApp_tensor_hom _ _).trans ?_)
  refine Eq.trans ?_ (F.map_comp (homCoupon X ⊗ₘ homCoupon Y)
    (μ (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid) X Y)).symm
  have hTensor := FreeRigid.lift_map_tensorHom (S := S.withPivotalCoupons) fo
    (interpretCoupon fo fc) (homCoupon X) (homCoupon Y)
  have hCoupons := congrArg₂ (· ⊗ₘ ·) (rigidLift_map_homCoupon fo fc X)
    (rigidLift_map_homCoupon fo fc Y)
  exact congrArg₂ (· ≫ ·) (hTensor.trans hCoupons).symm hm.symm

private theorem rigidLift_map_relations {X Y : S.withPivotalCoupons.FreeRigid}
    {f g : X ⟶ Y} (h : Relations f g) :
    (rigidLift fo fc).map f = (rigidLift fo fc).map g := by
  cases h with
  | hom_inv X =>
    have h := congrArg₂ (· ≫ ·)
      (rigidLift_map_homCoupon fo fc X) (rigidLift_map_invCoupon fo fc X)
    exact ((rigidLift fo fc).map_comp _ _).trans
      (h.trans ((pivotalIsoApp _).hom_inv_id.trans ((rigidLift fo fc).map_id _).symm))
  | inv_hom X =>
    have h := congrArg₂ (· ≫ ·)
      (rigidLift_map_invCoupon fo fc X) (rigidLift_map_homCoupon fo fc X)
    have hid := (rigidLift fo fc).map_id ((Xᘁ : S.withPivotalCoupons.FreeRigid)ᘁ)
    exact ((rigidLift fo fc).map_comp _ _).trans
      (h.trans ((pivotalIsoApp _).inv_hom_id.trans hid.symm))
  | @naturality X Y f =>
    let F := rigidLift fo fc
    have hn := F.mapDoubleRightDualIso_hom_naturality f
    rw [rigidLift_mapDoubleRightDualIso_hom, rigidLift_mapDoubleRightDualIso_hom] at hn
    have hm : F.map (fᘁᘁ) = (F.map f)ᘁᘁ :=
      (Category.comp_id _).symm.trans (hn.trans (Category.id_comp _))
    refine (F.map_comp _ _).trans (Eq.trans ?_ (F.map_comp _ _).symm)
    rw [rigidLift_map_homCoupon, rigidLift_map_homCoupon]
    exact (pivotalIsoApp_hom_naturality (F.map f)).trans
      (congrArg ((pivotalIsoApp (F.obj X)).hom ≫ ·) hm.symm)
  | unit =>
    let F := rigidLift fo fc
    have hu := F.mapDoubleRightDualIso_unit
    simp only [F, FreeRigid.lift_ε, rigidLift_mapDoubleRightDualIso_hom] at hu
    -- Reduce the strict lift's object function before cancelling the identity constraints.
    change 𝟙 (𝟙_ D) ≫ F.map (ε (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid)) ≫
      𝟙 _ = ε (doubleRightDualFunctor D) ≫
      (doubleRightDualFunctor D).map (𝟙 (𝟙_ D)) at hu
    refine (rigidLift_map_homCoupon fo fc _).trans (pivotalIsoApp_unit_hom.trans ?_)
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) ((doubleRightDualFunctor D).map_id _).symm).trans
        (hu.symm.trans ((Category.id_comp _).trans (Category.comp_id _))))
  | tensor X Y => exact rigidLift_map_tensor_relation fo fc X Y

/-- Interpret the original generators in a pivotal category and extend to a strong pivotal
functor. Object and coupon interpretations can use arbitrary duality expressions. -/
noncomputable def lift : S.FreePivotal ⥤ D :=
  PresentedRigid.lift (R := Relations (S := S)) fo (interpretCoupon fo fc)
    (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h)

/-- The extension is strong monoidal. -/
@[no_expose]
noncomputable instance : (lift fo fc).Monoidal :=
  inferInstanceAs (PresentedRigid.lift (R := Relations (S := S)) fo (interpretCoupon fo fc)
    (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h)).Monoidal

/-- The extension evaluates a formal object using the chosen duals of the target. -/
theorem lift_obj (X : S.withPivotalCoupons.FreeRigid) :
    (lift fo fc).obj (quotientFunctor.obj X) = RigidObject.eval fo X.as :=
  (rfl)

/-- The extension sends each generating object to its assigned object. -/
@[simp]
theorem lift_obj_of (a : S.Obj) : (lift fo fc).obj (of a) = fo a :=
  lift_obj fo fc (FreeRigid.of a)

/-- The extension takes the original coupon to its assigned morphism. -/
@[simp]
theorem lift_map_coupon (g : S.Coupon) :
    (lift fo fc).map (coupon g) =
      eqToHom (lift_obj fo fc ⟨S.src g⟩) ≫ fc g ≫
        eqToHom (lift_obj fo fc ⟨S.tgt g⟩).symm := by
  have h := PresentedRigid.lift_map (R := Relations (S := S)) fo (interpretCoupon fo fc)
    (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h)
    (FreeRigid.coupon (S := S.withPivotalCoupons) (Sum.inl g))
  have hc := FreeRigid.lift_map_coupon (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)
    (Sum.inl g)
  exact (h.trans hc).trans
    ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

/-- The extension sends the adjoined pivotal isomorphism to the target's pivotal isomorphism
along the bidual comparison. -/
instance : (lift fo fc).IsPivotal := by
  apply Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mpr
  rintro ⟨X⟩
  have h := CategoryTheory.Quotient.lift_mapDoubleRightDualIso_obj
    (r := HomRel.MonoidalClosure (Relations (S := S))) (rigidLift fo fc)
    (fun _ _ _ _ h ↦ HomRel.MonoidalClosure.map_eq
      (fun _ _ _ _ hr ↦ rigidLift_map_relations fo fc hr) h) X
  have hc := (congrArg Iso.hom h).trans (rigidLift_mapDoubleRightDualIso_hom fo fc X)
  -- The object is the class of X, so its pivotal component is the class of homCoupon X.
  change (lift fo fc).map (pivotalIsoApp (quotientFunctor.obj X)).hom ≫ _ = _
  rw [← quotientFunctor_map_homCoupon]
  have hm := PresentedRigid.lift_map (R := Relations (S := S)) fo (interpretCoupon fo fc)
    (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h) (homCoupon X)
  exact (congrArg₂ (· ≫ ·) (hm.trans (rigidLift_map_homCoupon fo fc X)) hc).trans
    (Category.comp_id _)

end Lift

section Uniqueness

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
  (F G : S.FreePivotal ⥤ D) [F.Monoidal] [G.Monoidal]
  (e : ∀ a, F.obj (of a) ≅ G.obj (of a))

private theorem wordIso_hom_comp_bidualComparison (X : S.withPivotalCoupons.FreeRigid) :
    (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e
      X.as.rightDual.rightDual).hom ≫ ((quotientFunctor ⋙ G).mapDoubleRightDualIso X).hom =
      ((quotientFunctor ⋙ F).mapDoubleRightDualIso X).hom ≫
        (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e X.as).homᘁᘁ := by
  let A := quotientFunctor ⋙ F
  let B := quotientFunctor ⋙ G
  let w := FreeRigid.wordIso A B e
  have h₁ : (w X.as.rightDual).inv =
      (B.mapRightDualIso X).hom ≫ (w X.as).homᘁ ≫ (A.mapRightDualIso X).inv := by
    refine (FreeRigid.wordIso_rightDual_inv A B e X).trans ?_
    refine ((Iso.eq_comp_inv (A.mapRightDualIso X)).2 ?_).trans (Category.assoc _ _ _)
    rw [Functor.mapRightDualIso_hom_eq_rightMate, Functor.mapRightDualIso_hom_eq_rightMate,
      rightAdjointMate_eq_rightMate]
    simpa only [ExactPairing.rightDualIso_hom] using
      (ExactPairing.rightDualIso_hom_comp_rightMate
        (A.mapExactPairing X Xᘁ) HasRightDual.exact (B.mapExactPairing X Xᘁ) HasRightDual.exact
        (w X.as).hom).symm
  have hw : (w X.as.rightDual.rightDual).hom ≫ (B.mapRightDualIso Xᘁ).hom =
      (A.mapRightDualIso Xᘁ).hom ≫ (w X.as.rightDual).invᘁ := by
    rw [Functor.mapRightDualIso_hom_eq_rightMate, Functor.mapRightDualIso_hom_eq_rightMate,
      rightAdjointMate_eq_rightMate]
    have h := (ExactPairing.rightDualIso_hom_comp_rightMate
      (B.mapExactPairing Xᘁ (Xᘁ : S.withPivotalCoupons.FreeRigid)ᘁ) HasRightDual.exact
      (A.mapExactPairing Xᘁ (Xᘁ : S.withPivotalCoupons.FreeRigid)ᘁ) HasRightDual.exact
      (w X.as.rightDual).inv).symm
    simp only [ExactPairing.rightDualIso_hom] at h
    -- The formal right dual has underlying expression X.as.rightDual by construction.
    exact (congrArg (· ≫ _) (FreeRigid.wordIso_rightDual_hom A B e Xᘁ)).trans h
  have hm : (w X.as.rightDual).invᘁ ≫ (B.mapRightDualIso X).invᘁ =
      (A.mapRightDualIso X).invᘁ ≫ (w X.as).homᘁᘁ := by
    rw [← comp_rightAdjointMate, h₁, Iso.inv_hom_id_assoc, comp_rightAdjointMate]
  simp only [Functor.mapDoubleRightDualIso_hom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans (Category.assoc _ _ _).symm)))

variable [PivotalCategory D] [F.IsPivotal] [G.IsPivotal]

private theorem wordIso_pivotal_hom (X : S.withPivotalCoupons.FreeRigid) :
    F.map (pivotalIsoApp (quotientFunctor.obj X)).hom ≫
      (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e
        X.as.rightDual.rightDual).hom =
    (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e X.as).hom ≫
      G.map (pivotalIsoApp (quotientFunctor.obj X)).hom := by
  let A := quotientFunctor ⋙ F
  let B := quotientFunctor ⋙ G
  let w := FreeRigid.wordIso A B e
  have h₂ := wordIso_hom_comp_bidualComparison F G e X
  have comparison (K : S.FreePivotal ⥤ D) [K.Monoidal] :
      ((quotientFunctor ⋙ K).mapDoubleRightDualIso X).hom =
        (K.mapDoubleRightDualIso (quotientFunctor.obj X)).hom := by
    simp only [Functor.mapDoubleRightDualIso_comp, Iso.trans_hom, Functor.mapIso_hom,
      CategoryTheory.Quotient.functor_mapDoubleRightDualIso_hom]
    exact (congrArg (· ≫ _) (K.map_id _)).trans (Category.id_comp _)
  rw [show (B.mapDoubleRightDualIso X).hom = _ from comparison G,
    show (A.mapDoubleRightDualIso X).hom = _ from comparison F] at h₂
  have hF := F.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mp
    inferInstance (quotientFunctor.obj X)
  have hG := G.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mp
    inferInstance (quotientFunctor.obj X)
  rw [← cancel_mono (G.mapDoubleRightDualIso (quotientFunctor.obj X)).hom, Category.assoc,
    Category.assoc, h₂, ← Category.assoc, hF, hG]
  exact (pivotalIsoApp_hom_naturality (w X.as).hom).symm

variable
  (he : ∀ g, F.map (coupon g) ≫
      (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e (S.tgt g)).hom =
    (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e (S.src g)).hom ≫
      G.map (coupon g))

/-- An isomorphism on the original generators, compatible with their coupon maps, extends to
a monoidal natural isomorphism of pivotal functors. -/
def monoidalNatIso : F ≅ G :=
  PresentedRigid.monoidalNatIso F G e (by
    rintro (g | X | X)
    · exact he g
    · exact ((congrArg (fun f ↦ F.map f ≫ _) (quotientFunctor_map_homCoupon ⟨X⟩)).trans
        (wordIso_pivotal_hom F G e ⟨X⟩)).trans
          (congrArg (fun f ↦ _ ≫ G.map f) (quotientFunctor_map_homCoupon ⟨X⟩).symm)
    · let J := pivotalIsoApp (quotientFunctor.obj ⟨X⟩ : S.FreePivotal)
      have h := wordIso_pivotal_hom F G e ⟨X⟩
      have h' : (F.mapIso J).inv ≫
          (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e X).hom =
          (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e
            X.rightDual.rightDual).hom ≫
            (G.mapIso J).inv := by
        apply (Iso.inv_comp_eq (F.mapIso J)).2
        exact ((Iso.eq_comp_inv (G.mapIso J)).2 h.symm).trans (Category.assoc _ _ _)
      refine (congrArg (fun f ↦ F.map f ≫ _) (quotientFunctor_map_invCoupon ⟨X⟩)).trans
        (h'.trans ?_)
      exact congrArg (fun f ↦ _ ≫ G.map f) (quotientFunctor_map_invCoupon ⟨X⟩).symm)

/-- The extension of a compatible family of isomorphisms on generators is monoidal. -/
instance : (monoidalNatIso F G e he).hom.IsMonoidal := by
  unfold monoidalNatIso
  infer_instance

/-- The component on a formal object is the comparison obtained by tensoring and taking
mates of the generating isomorphisms. -/
theorem monoidalNatIso_hom_app (X : S.withPivotalCoupons.FreeRigid) :
    (monoidalNatIso F G e he).hom.app (quotientFunctor.obj X) =
      (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e X.as).hom :=
  PresentedRigid.monoidalNatIso_hom_app ..

/-- The extended monoidal natural isomorphism restricts to the given isomorphisms on generators. -/
@[simp]
theorem monoidalNatIso_hom_app_of (a : S.Obj) :
    (monoidalNatIso F G e he).hom.app (of a) = (e a).hom :=
  PresentedRigid.monoidalNatIso_hom_app_of ..

end Uniqueness

/-- Monoidal natural transformations out of the pivotal presentation are determined by their
components on the generating objects. -/
theorem natTrans_ext {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    {F G : S.FreePivotal ⥤ D} [F.Monoidal] [G.Monoidal] {α β : F ⟶ G}
    [α.IsMonoidal] [β.IsMonoidal] (h : ∀ a, α.app (of a) = β.app (of a)) : α = β :=
  PresentedRigid.natTrans_ext h

end FreePivotal
end TauCeti.DualitySignature
