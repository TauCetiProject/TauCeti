/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Presentation.Rigid
public import TauCeti.CategoryTheory.Quotient.Pivotal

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
`CategoryTheory.Quotient.pivotalCategoryOfMap` to obtain the descended structure from
the presentation relations.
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

/-- The forward summand of the enlarged signature gives the forward pivotal coupon. -/
@[simp]
theorem freeRigid_coupon_hom (X : S.withPivotalCoupons.FreeRigid) :
    FreeRigid.coupon (S := S.withPivotalCoupons) (Sum.inr (Sum.inl X.as)) = homCoupon X :=
  (rfl)

/-- The inverse summand of the enlarged signature gives the inverse pivotal coupon. -/
@[simp]
theorem freeRigid_coupon_inv (X : S.withPivotalCoupons.FreeRigid) :
    FreeRigid.coupon (S := S.withPivotalCoupons) (Sum.inr (Sum.inr X.as)) = invCoupon X :=
  (rfl)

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

/-- The original summand of the enlarged signature projects to the original generating coupon. -/
@[simp]
theorem quotientFunctor_map_coupon (g : S.Coupon) :
    quotientFunctor.map (FreeRigid.coupon (S := S.withPivotalCoupons) (Sum.inl g)) = coupon g :=
  (rfl)

/-- The quotient classes of the adjoined pivotal coupons give the pivotal structure. -/
@[no_expose]
noncomputable instance : PivotalCategory S.FreePivotal :=
  CategoryTheory.Quotient.pivotalCategoryOfMap (r := HomRel.MonoidalClosure Relations)
    homCoupon invCoupon
    (fun X => PresentedRigid.sound (Relations.hom_inv X))
    (fun X => PresentedRigid.sound (Relations.inv_hom X))
    (fun f => PresentedRigid.sound (Relations.naturality f))
    (PresentedRigid.sound Relations.unit)
    (fun X Y => PresentedRigid.sound (Relations.tensor X Y))

/-- The forward pivotal coupon is the component of the pivotal isomorphism in the quotient. -/
@[simp]
theorem quotientFunctor_map_homCoupon (X : S.withPivotalCoupons.FreeRigid) :
    quotientFunctor.map (homCoupon X) = (pivotalIsoApp (quotientFunctor.obj X)).hom := by
  symm
  exact CategoryTheory.Quotient.pivotalCategoryOfMap_hom_app
    (naturality := fun f => PresentedRigid.sound (Relations.naturality f)) ..

/-- The inverse pivotal coupon is the inverse component of the pivotal isomorphism. -/
@[simp]
theorem quotientFunctor_map_invCoupon (X : S.withPivotalCoupons.FreeRigid) :
    quotientFunctor.map (invCoupon X) = (pivotalIsoApp (quotientFunctor.obj X)).inv := by
  symm
  exact CategoryTheory.Quotient.pivotalCategoryOfMap_inv_app
    (naturality := fun f => PresentedRigid.sound (Relations.naturality f)) ..

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
  [PivotalCategory D] (fo : S.Obj → D)
  (fc : ∀ g : S.Coupon, RigidObject.eval fo (S.src g) ⟶ RigidObject.eval fo (S.tgt g))

/-- The canonical interpretation of the enlarged signature: original coupons are sent to `fc`,
and the adjoined coupons to the components of the target's pivotal isomorphism and its inverse. -/
noncomputable def interpretCoupon : (g : S.withPivotalCoupons.Coupon) →
    RigidObject.eval fo (S.withPivotalCoupons.src g) ⟶
      RigidObject.eval fo (S.withPivotalCoupons.tgt g)
  | .inl g => fc g
  | .inr (.inl X) => (pivotalIsoApp (RigidObject.eval fo X)).hom
  | .inr (.inr X) => (pivotalIsoApp (RigidObject.eval fo X)).inv

/-- An original coupon is interpreted by its assigned morphism. -/
@[simp]
theorem interpretCoupon_inl (g : S.Coupon) : interpretCoupon fo fc (.inl g) = fc g :=
  (rfl)

/-- A forward pivotal coupon is interpreted by the target's pivotal isomorphism. -/
@[simp]
theorem interpretCoupon_inr_inl (X : RigidObject S.Obj) :
    interpretCoupon fo fc (.inr (.inl X)) = (pivotalIsoApp (RigidObject.eval fo X)).hom :=
  (rfl)

/-- An inverse pivotal coupon is interpreted by the inverse of the target's pivotal
isomorphism. -/
@[simp]
theorem interpretCoupon_inr_inr (X : RigidObject S.Obj) :
    interpretCoupon fo fc (.inr (.inr X)) = (pivotalIsoApp (RigidObject.eval fo X)).inv :=
  (rfl)

private noncomputable abbrev rigidLift : S.withPivotalCoupons.FreeRigid ⥤ D :=
  FreeRigid.lift (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)

/-- The canonical free rigid interpretation sends a forward pivotal coupon to the target's pivotal
isomorphism. -/
@[simp]
theorem freeRigid_lift_map_homCoupon (X : S.withPivotalCoupons.FreeRigid) :
    (FreeRigid.lift (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)).map (homCoupon X) =
      (pivotalIsoApp
        ((FreeRigid.lift (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)).obj X)).hom :=
  FreeRigid.lift_map_coupon ..

/-- The canonical free rigid interpretation sends an inverse pivotal coupon to the inverse of the
target's pivotal isomorphism. -/
@[simp]
theorem freeRigid_lift_map_invCoupon (X : S.withPivotalCoupons.FreeRigid) :
    (FreeRigid.lift (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)).map (invCoupon X) =
      (pivotalIsoApp
        ((FreeRigid.lift (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)).obj X)).inv :=
  FreeRigid.lift_map_coupon ..

private theorem rigidLift_map_tensor_relation (X Y : S.withPivotalCoupons.FreeRigid) :
    (rigidLift fo fc).map (homCoupon (X ⊗ Y)) =
      (rigidLift fo fc).map ((homCoupon X ⊗ₘ homCoupon Y) ≫
        μ (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid) X Y) := by
  let F := rigidLift fo fc
  -- `FreeRigid.lift_obj_tensor` and `FreeRigid.lift_obj_rightDual` are definitional:
  -- the image of a tensor or a bidual is the tensor or bidual of the images.
  -- Congruence composes the coupon and tensorator equalities at these common endpoints
  -- without having to rewrite between compositions indexed by the two object expressions.
  refine (freeRigid_lift_map_homCoupon fo fc _).trans
    ((pivotalIsoApp_tensor_hom _ _).trans ?_)
  refine Eq.trans ?_ (F.map_comp (homCoupon X ⊗ₘ homCoupon Y)
    (μ (doubleRightDualFunctor S.withPivotalCoupons.FreeRigid) X Y)).symm
  have hTensor := FreeRigid.lift_map_tensorHom (S := S.withPivotalCoupons) fo
    (interpretCoupon fo fc) (homCoupon X) (homCoupon Y)
  have hCoupons := congrArg₂ (· ⊗ₘ ·) (freeRigid_lift_map_homCoupon fo fc X)
    (freeRigid_lift_map_homCoupon fo fc Y)
  exact congrArg₂ (· ≫ ·) (hTensor.trans hCoupons).symm
    (FreeRigid.lift_map_doubleRightDualFunctor_μ (S := S.withPivotalCoupons) fo
      (interpretCoupon fo fc) X Y).symm

private theorem rigidLift_map_relations {X Y : S.withPivotalCoupons.FreeRigid}
    {f g : X ⟶ Y} (h : Relations f g) :
    (rigidLift fo fc).map f = (rigidLift fo fc).map g := by
  cases h with
  | hom_inv X =>
    have h := congrArg₂ (· ≫ ·)
      (freeRigid_lift_map_homCoupon fo fc X) (freeRigid_lift_map_invCoupon fo fc X)
    exact ((rigidLift fo fc).map_comp _ _).trans
      (h.trans ((pivotalIsoApp _).hom_inv_id.trans ((rigidLift fo fc).map_id _).symm))
  | inv_hom X =>
    -- Applying `FreeRigid.lift_obj_rightDual` twice identifies the image of the formal
    -- bidual with the target bidual definitionally. Compose the equalities directly so
    -- the target `inv_hom_id` and the source `map_id` can use their own object expressions.
    have h := congrArg₂ (· ≫ ·)
      (freeRigid_lift_map_invCoupon fo fc X) (freeRigid_lift_map_homCoupon fo fc X)
    have hid := (rigidLift fo fc).map_id ((Xᘁ : S.withPivotalCoupons.FreeRigid)ᘁ)
    exact ((rigidLift fo fc).map_comp _ _).trans
      (h.trans ((pivotalIsoApp _).inv_hom_id.trans hid.symm))
  | @naturality X Y f =>
    let F := rigidLift fo fc
    refine (F.map_comp _ _).trans (Eq.trans ?_ (F.map_comp _ _).symm)
    rw [freeRigid_lift_map_homCoupon, freeRigid_lift_map_homCoupon]
    -- The bidual functor maps by taking two right mates, and `FreeRigid.lift_obj_rightDual`
    -- identifies their endpoints definitionally. Use congruence to paste the double-mate
    -- comparison into the naturality square at the common bidual endpoint.
    exact (pivotalIsoApp_hom_naturality (F.map f)).trans
      (congrArg ((pivotalIsoApp (F.obj X)).hom ≫ ·)
        (FreeRigid.lift_map_rightAdjointMate_rightAdjointMate (S := S.withPivotalCoupons) fo
          (interpretCoupon fo fc) f).symm)
  | unit =>
    -- `FreeRigid.lift_obj_tensorUnit` and two applications of `FreeRigid.lift_obj_rightDual`
    -- identify the unit and its bidual definitionally. Chain the equations directly at
    -- those endpoints, letting the pivotal unit law use the target's own unit object.
    exact (freeRigid_lift_map_homCoupon fo fc _).trans (pivotalIsoApp_unit_hom.trans
      (FreeRigid.lift_map_doubleRightDualFunctor_ε (S := S.withPivotalCoupons) fo
        (interpretCoupon fo fc)).symm)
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
@[simp low]
theorem lift_obj (X : S.withPivotalCoupons.FreeRigid) :
    (lift fo fc).obj (quotientFunctor.obj X) = RigidObject.eval fo X.as :=
  (rfl)

/-- The extension sends each generating object to its assigned object. -/
@[simp]
theorem lift_obj_of (a : S.Obj) : (lift fo fc).obj (of a) = fo a :=
  lift_obj fo fc (FreeRigid.of a)

/-- The extension preserves the tensor unit on objects. -/
@[simp]
theorem lift_obj_tensorUnit : (lift fo fc).obj (𝟙_ S.FreePivotal) = 𝟙_ D :=
  (rfl)

/-- The extension preserves tensor products on objects. -/
@[simp]
theorem lift_obj_tensor (X Y : S.FreePivotal) :
    (lift fo fc).obj (X ⊗ Y) = (lift fo fc).obj X ⊗ (lift fo fc).obj Y :=
  (rfl)

/-- The extension preserves chosen right duals on objects. -/
@[simp]
theorem lift_obj_rightDual (X : S.FreePivotal) :
    (lift fo fc).obj Xᘁ = ((lift fo fc).obj X)ᘁ :=
  (rfl)

/-- The extension preserves chosen left duals on objects. -/
@[simp]
theorem lift_obj_leftDual (X : S.FreePivotal) :
    (lift fo fc).obj (ᘁX) = ᘁ((lift fo fc).obj X) :=
  (rfl)

-- State the transports explicitly for the sealed lift. After unfolding, the presented
-- rigid lift preserves the tensor and unit objects definitionally, so they are identities.

/-- The lift preserves left whiskering. -/
@[simp]
theorem lift_map_whiskerLeft (X : S.FreePivotal) {Y Z : S.FreePivotal} (f : Y ⟶ Z) :
    (lift fo fc).map (X ◁ f) =
      eqToHom (lift_obj_tensor fo fc X Y) ≫
        ((lift fo fc).obj X ◁ (lift fo fc).map f) ≫
          eqToHom (lift_obj_tensor fo fc X Z).symm := by
  unfold lift
  refine (PresentedRigid.lift_map_whiskerLeft ..).trans ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The lift preserves right whiskering. -/
@[simp]
theorem lift_map_whiskerRight {X Y : S.FreePivotal} (f : X ⟶ Y) (Z : S.FreePivotal) :
    (lift fo fc).map (f ▷ Z) =
      eqToHom (lift_obj_tensor fo fc X Z) ≫
        ((lift fo fc).map f ▷ (lift fo fc).obj Z) ≫
          eqToHom (lift_obj_tensor fo fc Y Z).symm := by
  unfold lift
  refine (PresentedRigid.lift_map_whiskerRight ..).trans ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The lift preserves tensor products of morphisms. -/
@[simp]
theorem lift_map_tensorHom {X Y X' Y' : S.FreePivotal} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (lift fo fc).map (f ⊗ₘ g) =
      eqToHom (lift_obj_tensor fo fc X X') ≫
        ((lift fo fc).map f ⊗ₘ (lift fo fc).map g) ≫
          eqToHom (lift_obj_tensor fo fc Y Y').symm := by
  unfold lift
  refine (PresentedRigid.lift_map_tensorHom ..).trans ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The lift sends the forward associator to the forward associator of the target. -/
@[simp]
theorem lift_map_associator_hom (X Y Z : S.FreePivotal) :
    (lift fo fc).map (α_ X Y Z).hom =
      eqToHom ((lift_obj_tensor fo fc (X ⊗ Y) Z).trans
        (congrArg (· ⊗ (lift fo fc).obj Z) (lift_obj_tensor fo fc X Y))) ≫
        (α_ ((lift fo fc).obj X) ((lift fo fc).obj Y) ((lift fo fc).obj Z)).hom ≫
          eqToHom ((lift_obj_tensor fo fc X (Y ⊗ Z)).trans
            (congrArg ((lift fo fc).obj X ⊗ ·) (lift_obj_tensor fo fc Y Z))).symm := by
  unfold lift
  refine (PresentedRigid.lift_map_associator_hom ..).trans ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The lift sends the inverse associator to the inverse associator of the target. -/
@[simp]
theorem lift_map_associator_inv (X Y Z : S.FreePivotal) :
    (lift fo fc).map (α_ X Y Z).inv =
      eqToHom ((lift_obj_tensor fo fc X (Y ⊗ Z)).trans
        (congrArg ((lift fo fc).obj X ⊗ ·) (lift_obj_tensor fo fc Y Z))) ≫
        (α_ ((lift fo fc).obj X) ((lift fo fc).obj Y) ((lift fo fc).obj Z)).inv ≫
          eqToHom ((lift_obj_tensor fo fc (X ⊗ Y) Z).trans
            (congrArg (· ⊗ (lift fo fc).obj Z) (lift_obj_tensor fo fc X Y))).symm := by
  unfold lift
  refine (PresentedRigid.lift_map_associator_inv ..).trans ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

-- Use the unitor lemmas explicitly, as for the rigid lift: the monoidal functor
-- unitality simp rules can rewrite target unitors back into mapped unitors.

/-- The lift sends the forward left unitor to the forward left unitor of the target. -/
theorem lift_map_leftUnitor_hom (X : S.FreePivotal) :
    (lift fo fc).map (λ_ X).hom =
      eqToHom ((lift_obj_tensor fo fc (𝟙_ _) X).trans
        (congrArg (· ⊗ (lift fo fc).obj X) (lift_obj_tensorUnit fo fc))) ≫
        (λ_ ((lift fo fc).obj X)).hom := by
  unfold lift
  exact (PresentedRigid.lift_map_leftUnitor_hom ..).trans (Category.id_comp _).symm

/-- The lift sends the inverse left unitor to the inverse left unitor of the target. -/
theorem lift_map_leftUnitor_inv (X : S.FreePivotal) :
    (lift fo fc).map (λ_ X).inv =
      (λ_ ((lift fo fc).obj X)).inv ≫
        eqToHom ((lift_obj_tensor fo fc (𝟙_ _) X).trans
          (congrArg (· ⊗ (lift fo fc).obj X) (lift_obj_tensorUnit fo fc))).symm := by
  unfold lift
  exact (PresentedRigid.lift_map_leftUnitor_inv ..).trans (Category.comp_id _).symm

/-- The lift sends the forward right unitor to the forward right unitor of the target. -/
theorem lift_map_rightUnitor_hom (X : S.FreePivotal) :
    (lift fo fc).map (ρ_ X).hom =
      eqToHom ((lift_obj_tensor fo fc X (𝟙_ _)).trans
        (congrArg ((lift fo fc).obj X ⊗ ·) (lift_obj_tensorUnit fo fc))) ≫
        (ρ_ ((lift fo fc).obj X)).hom := by
  unfold lift
  exact (PresentedRigid.lift_map_rightUnitor_hom ..).trans (Category.id_comp _).symm

/-- The lift sends the inverse right unitor to the inverse right unitor of the target. -/
theorem lift_map_rightUnitor_inv (X : S.FreePivotal) :
    (lift fo fc).map (ρ_ X).inv =
      (ρ_ ((lift fo fc).obj X)).inv ≫
        eqToHom ((lift_obj_tensor fo fc X (𝟙_ _)).trans
          (congrArg ((lift fo fc).obj X ⊗ ·) (lift_obj_tensorUnit fo fc))).symm := by
  unfold lift
  exact (PresentedRigid.lift_map_rightUnitor_inv ..).trans (Category.comp_id _).symm

-- After unfolding the lift, it preserves unit, tensor and dual objects definitionally.
-- The transports in the comparison lemmas below therefore reduce to identities.
/-- The unit comparison is transport along strict preservation of the unit. -/
@[simp]
theorem lift_ε : ε (lift fo fc) = eqToHom (lift_obj_tensorUnit fo fc).symm := by
  unfold lift
  exact PresentedRigid.lift_ε ..

/-- The inverse unit comparison is transport along strict preservation of the unit. -/
@[simp]
theorem lift_η :
    Functor.OplaxMonoidal.η (lift fo fc) = eqToHom (lift_obj_tensorUnit fo fc) := by
  unfold lift
  exact PresentedRigid.lift_η ..

/-- The tensorator is transport along strict preservation of tensor products. -/
@[simp]
theorem lift_μ (X Y : S.FreePivotal) :
    μ (lift fo fc) X Y = eqToHom (lift_obj_tensor fo fc X Y).symm := by
  unfold lift
  exact PresentedRigid.lift_μ ..

/-- The inverse tensorator is transport along strict preservation of tensor products. -/
@[simp]
theorem lift_δ (X Y : S.FreePivotal) :
    Functor.OplaxMonoidal.δ (lift fo fc) X Y = eqToHom (lift_obj_tensor fo fc X Y) := by
  unfold lift
  exact PresentedRigid.lift_δ ..

/-- The right-dual comparison is transport along strict preservation of the chosen dual. -/
@[simp]
theorem lift_mapRightDualIso (X : S.FreePivotal) :
    (lift fo fc).mapRightDualIso X = eqToIso (lift_obj_rightDual fo fc X) := by
  unfold lift
  exact PresentedRigid.lift_mapRightDualIso ..

/-- The left-dual comparison is transport along strict preservation of the chosen dual. -/
@[simp]
theorem lift_mapLeftDualIso (X : S.FreePivotal) :
    (lift fo fc).mapLeftDualIso X = eqToIso (lift_obj_leftDual fo fc X) := by
  unfold lift
  exact PresentedRigid.lift_mapLeftDualIso ..

/-- The bidual comparison is transport along two applications of right-dual preservation. -/
@[simp]
theorem lift_mapDoubleRightDualIso (X : S.FreePivotal) :
    (lift fo fc).mapDoubleRightDualIso X =
      eqToIso ((lift_obj_rightDual fo fc Xᘁ).trans
        (congrArg (fun Y : D ↦ Yᘁ) (lift_obj_rightDual fo fc X))) := by
  unfold lift
  exact PresentedRigid.lift_mapDoubleRightDualIso ..

/-- The lift takes right-dual evaluation to right-dual evaluation in the target. -/
@[simp]
theorem lift_map_evaluation_rightDual (X : S.FreePivotal) :
    (lift fo fc).map (ε_ X Xᘁ) =
      eqToHom ((lift_obj_tensor fo fc Xᘁ X).trans
        (congrArg (· ⊗ (lift fo fc).obj X) (lift_obj_rightDual fo fc X))) ≫
        ε_ ((lift fo fc).obj X) ((lift fo fc).obj X)ᘁ ≫
          eqToHom (lift_obj_tensorUnit fo fc).symm := by
  unfold lift
  refine (PresentedRigid.lift_map_evaluation_rightDual (R := Relations (S := S)) fo
    (interpretCoupon fo fc) (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h) X).trans ?_
  -- The lift preserves tensor and unit objects and the right dual definitionally.
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The lift takes right-dual coevaluation to right-dual coevaluation in the target. -/
@[simp]
theorem lift_map_coevaluation_rightDual (X : S.FreePivotal) :
    (lift fo fc).map (η_ X Xᘁ) =
      eqToHom (lift_obj_tensorUnit fo fc) ≫
        η_ ((lift fo fc).obj X) ((lift fo fc).obj X)ᘁ ≫
          eqToHom (((lift_obj_tensor fo fc X Xᘁ).trans
            (congrArg ((lift fo fc).obj X ⊗ ·) (lift_obj_rightDual fo fc X))).symm) := by
  unfold lift
  refine (PresentedRigid.lift_map_coevaluation_rightDual (R := Relations (S := S)) fo
    (interpretCoupon fo fc) (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h) X).trans ?_
  -- The lift preserves tensor and unit objects and the right dual definitionally.
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The lift takes left-dual evaluation to left-dual evaluation in the target. -/
@[simp]
theorem lift_map_evaluation_leftDual (X : S.FreePivotal) :
    (lift fo fc).map (ε_ (ᘁX) X) =
      eqToHom ((lift_obj_tensor fo fc X (ᘁX)).trans
        (congrArg ((lift fo fc).obj X ⊗ ·) (lift_obj_leftDual fo fc X))) ≫
        ε_ (ᘁ((lift fo fc).obj X)) ((lift fo fc).obj X) ≫
          eqToHom (lift_obj_tensorUnit fo fc).symm := by
  unfold lift
  refine (PresentedRigid.lift_map_evaluation_leftDual (R := Relations (S := S)) fo
    (interpretCoupon fo fc) (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h) X).trans ?_
  -- The lift preserves tensor and unit objects and the left dual definitionally.
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The lift takes left-dual coevaluation to left-dual coevaluation in the target. -/
@[simp]
theorem lift_map_coevaluation_leftDual (X : S.FreePivotal) :
    (lift fo fc).map (η_ (ᘁX) X) =
      eqToHom (lift_obj_tensorUnit fo fc) ≫
        η_ (ᘁ((lift fo fc).obj X)) ((lift fo fc).obj X) ≫
          eqToHom (((lift_obj_tensor fo fc (ᘁX) X).trans
            (congrArg (· ⊗ (lift fo fc).obj X) (lift_obj_leftDual fo fc X))).symm) := by
  unfold lift
  refine (PresentedRigid.lift_map_coevaluation_leftDual (R := Relations (S := S)) fo
    (interpretCoupon fo fc) (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h) X).trans ?_
  -- The lift preserves tensor and unit objects and the left dual definitionally.
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- On the class of a morphism of the enlarged free rigid category, the extension is the free rigid
interpretation with coupon images `interpretCoupon fo fc`, up to the transports of `lift_obj`. -/
@[simp]
theorem lift_map {X Y : S.withPivotalCoupons.FreeRigid} (f : X ⟶ Y) :
    (lift fo fc).map (quotientFunctor.map f) =
      eqToHom ((lift_obj fo fc X).trans
        (FreeRigid.lift_obj (S := S.withPivotalCoupons) fo (interpretCoupon fo fc) X).symm) ≫
        (FreeRigid.lift (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)).map f ≫
          eqToHom ((FreeRigid.lift_obj (S := S.withPivotalCoupons) fo
            (interpretCoupon fo fc) Y).trans (lift_obj fo fc Y).symm) :=
  (PresentedRigid.lift_map (R := Relations (S := S)) fo (interpretCoupon fo fc)
    (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h) f).trans
    -- Both lifts evaluate the same formal object definitionally, so the transports are identities.
    ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

/-- The extension takes the original coupon to its assigned morphism. -/
@[simp]
theorem lift_map_coupon (g : S.Coupon) :
    (lift fo fc).map (coupon g) =
      eqToHom (lift_obj fo fc ⟨S.src g⟩) ≫ fc g ≫
        eqToHom (lift_obj fo fc ⟨S.tgt g⟩).symm :=
  (lift_map fo fc (FreeRigid.coupon (S := S.withPivotalCoupons) (Sum.inl g))).trans
    (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _)
      (FreeRigid.lift_map_coupon (S := S.withPivotalCoupons) fo (interpretCoupon fo fc)
        (Sum.inl g)))

/-- The extension sends the adjoined pivotal isomorphism to the target's pivotal isomorphism
along the bidual comparison. -/
instance : (lift fo fc).IsPivotal := by
  apply Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mpr
  rintro ⟨X⟩
  -- The object is the class of X, so its pivotal component is the class of homCoupon X.
  change (lift fo fc).map (pivotalIsoApp (quotientFunctor.obj X)).hom ≫ _ = _
  rw [← quotientFunctor_map_homCoupon]
  have hc := congrArg Iso.hom
    (PresentedRigid.lift_mapDoubleRightDualIso (R := Relations (S := S)) fo
      (interpretCoupon fo fc) (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h)
      (quotientFunctor.obj X))
  have hm := PresentedRigid.lift_map (R := Relations (S := S)) fo (interpretCoupon fo fc)
    (fun _ _ _ _ h ↦ rigidLift_map_relations fo fc h) (homCoupon X)
  -- The pivotal lift is the presented rigid lift. At the class of X, its object
  -- map is the free rigid lift's object map at X, including at the chosen bidual.
  exact (congrArg₂ (· ≫ ·) (hm.trans (freeRigid_lift_map_homCoupon fo fc X)) hc).trans
    (Category.comp_id _)

/-- The lift maps the forward pivotal component to the target component followed by transport. -/
@[simp]
theorem lift_map_pivotalIsoApp_hom (X : S.FreePivotal) :
    (lift fo fc).map (pivotalIsoApp X).hom =
      (pivotalIsoApp ((lift fo fc).obj X)).hom ≫
        eqToHom (((lift_obj_rightDual fo fc Xᘁ).trans
          (congrArg (fun Y : D ↦ Yᘁ) (lift_obj_rightDual fo fc X))).symm) := by
  rw [Functor.IsPivotal.map_pivotalIsoApp_hom, ← Functor.mapDoubleRightDualIso_inv,
    lift_mapDoubleRightDualIso, eqToIso.inv]

/-- The lift maps the inverse pivotal component to transport followed by the target component. -/
@[simp]
theorem lift_map_pivotalIsoApp_inv (X : S.FreePivotal) :
    (lift fo fc).map (pivotalIsoApp X).inv =
      eqToHom ((lift_obj_rightDual fo fc Xᘁ).trans
        (congrArg (fun Y : D ↦ Yᘁ) (lift_obj_rightDual fo fc X))) ≫
        (pivotalIsoApp ((lift fo fc).obj X)).inv := by
  exact (Iso.inv_eq_inv ((lift fo fc).mapIso (pivotalIsoApp X))
    (pivotalIsoApp ((lift fo fc).obj X) ≪≫
      eqToIso (((lift_obj_rightDual fo fc Xᘁ).trans
        (congrArg (fun Y : D ↦ Yᘁ) (lift_obj_rightDual fo fc X))).symm))).mpr
    (lift_map_pivotalIsoApp_hom fo fc X)

end Lift

section Uniqueness

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
  (F G : S.FreePivotal ⥤ D) [F.Monoidal] [G.Monoidal]
  (e : ∀ a, F.obj (of a) ≅ G.obj (of a))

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
  have h₂ := FreeRigid.wordIso_hom_comp_mapDoubleRightDualIso_hom A B e X
  have comparison (K : S.FreePivotal ⥤ D) [K.Monoidal] :
      ((quotientFunctor ⋙ K).mapDoubleRightDualIso X).hom =
        (K.mapDoubleRightDualIso (quotientFunctor.obj X)).hom := by
    simp only [Functor.mapDoubleRightDualIso_comp, Iso.trans_hom, Functor.mapIso_hom,
      CategoryTheory.Quotient.functor_mapDoubleRightDualIso_hom]
    -- The quotient's bidual of the class of X is definitionally the class of Xᘁᘁ.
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
    · rw [quotientFunctor_map_coupon]
      exact he g
    · rw [freeRigid_coupon_hom ⟨X⟩]
      exact ((congrArg (fun f ↦ F.map f ≫ _) (quotientFunctor_map_homCoupon ⟨X⟩)).trans
        (wordIso_pivotal_hom F G e ⟨X⟩)).trans
          (congrArg (fun f ↦ _ ≫ G.map f) (quotientFunctor_map_homCoupon ⟨X⟩).symm)
    · rw [freeRigid_coupon_inv ⟨X⟩]
      let J := pivotalIsoApp (quotientFunctor.obj ⟨X⟩ : S.FreePivotal)
      have h := wordIso_pivotal_hom F G e ⟨X⟩
      have h' := (CommSq.horiz_inv (f := F.mapIso J) (i := G.mapIso J) ⟨h⟩).w
      refine (congrArg (fun f ↦ F.map f ≫ _) (quotientFunctor_map_invCoupon ⟨X⟩)).trans
        (h'.trans ?_)
      exact congrArg (fun f ↦ _ ≫ G.map f) (quotientFunctor_map_invCoupon ⟨X⟩).symm)

/-- The extension of a compatible family of isomorphisms on generators is monoidal. -/
instance : (monoidalNatIso F G e he).hom.IsMonoidal := by
  unfold monoidalNatIso
  infer_instance

/-- The component on a formal object is the comparison obtained by tensoring and taking
mates of the generating isomorphisms. -/
@[simp]
theorem monoidalNatIso_hom_app (X : S.withPivotalCoupons.FreeRigid) :
    (monoidalNatIso F G e he).hom.app (quotientFunctor.obj X) =
      (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e X.as).hom :=
  PresentedRigid.monoidalNatIso_hom_app ..

/-- The extended monoidal natural isomorphism restricts to the given isomorphisms on generators. -/
theorem monoidalNatIso_hom_app_of (a : S.Obj) :
    (monoidalNatIso F G e he).hom.app (of a) = (e a).hom :=
  PresentedRigid.monoidalNatIso_hom_app_of ..

/-- The inverse component at a formal object is the inverse of the word comparison. -/
@[simp]
theorem monoidalNatIso_inv_app (X : S.withPivotalCoupons.FreeRigid) :
    (monoidalNatIso F G e he).inv.app (quotientFunctor.obj X) =
      (FreeRigid.wordIso (quotientFunctor ⋙ F) (quotientFunctor ⋙ G) e X.as).inv :=
  PresentedRigid.monoidalNatIso_inv_app ..

/-- At a generating object, the inverse component is the inverse of the given isomorphism. -/
theorem monoidalNatIso_inv_app_of (a : S.Obj) :
    (monoidalNatIso F G e he).inv.app (of a) = (e a).inv :=
  PresentedRigid.monoidalNatIso_inv_app_of ..

end Uniqueness

end FreePivotal
end TauCeti.DualitySignature
