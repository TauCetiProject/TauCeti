/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import TauCeti.CategoryTheory.Monoidal.Braided.Prod.Exchange
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Coherence
/-! # Commuting endofunctors from a product monoidal action

A left action of an ordinary product category gives two separated action
endofunctors. Their exchange is obtained from the unitors in the product category
and the native action associator; neither factor requires a braiding.

`productActionCommute` supplies the exchange as an isomorphism of endofunctors.
Its hom and inverse application formulas retain both action associators, while
`productActionCommute_naturality` permits arbitrary morphisms in both actors and
the acted-on category. The two unit conjugacies express compatibility with the
native action unit. The tensor hexagons needed for mixed pentagons are supplied
by `Product.Commute.Coherence`.
-/
public section
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
open CategoryTheory MonoidalCategory
open CategoryTheory.Prod
open scoped MonoidalLeftAction
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction (C × D) M]

/-- The separated product action endofunctors commute. The first action acts
inside the second; no braiding on either monoidal category is required. -/
def productActionCommute (c : C) (d : D) :
    actionLeft M (c, 𝟙_ D) ⋙ actionLeft M (𝟙_ C, d) ≅
      actionLeft M (𝟙_ C, d) ⋙ actionLeft M (c, 𝟙_ D) :=
  (actionLeftTensorIso M (𝟙_ C, d) (c, 𝟙_ D)).symm ≪≫
    (curriedAction (C × D) M).mapIso (productActorExchange c d) ≪≫
    actionLeftTensorIso M (c, 𝟙_ D) (𝟙_ C, d)

/-- The full commuting map retains its two native action associators and product exchange. -/
@[simp] theorem productActionCommute_hom_app (c : C) (d : D) (m : M) :
    (productActionCommute M c d).hom.app m =
    (αₗ (𝟙_ C, d) (c, 𝟙_ D) m).inv ≫
      (productActorExchange c d).hom ⊵ₗ m ≫ (αₗ (c, 𝟙_ D) (𝟙_ C, d) m).hom := by
  simp only [productActionCommute, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.mapIso_hom, actionLeftTensorIso_inv_app, actionLeftTensorIso_hom_app,
    curriedAction_map_app]
  rfl

/-- The inverse commuting map retains the opposite exchange and both native associators. -/
@[simp] theorem productActionCommute_inv_app (c : C) (d : D) (m : M) :
    (productActionCommute M c d).inv.app m =
      (αₗ (c, 𝟙_ D) (𝟙_ C, d) m).inv ≫
        (productActorExchange c d).inv ⊵ₗ m ≫ (αₗ (𝟙_ C, d) (c, 𝟙_ D) m).hom := by
  simp only [productActionCommute, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.mapIso_inv, actionLeftTensorIso_inv_app, actionLeftTensorIso_hom_app,
    curriedAction_map_app, Category.assoc]
  rfl

/-- The commuting Iso keeps the full action associator and genuine product unitors. -/
@[simp] theorem productActionCommute_app (c : C) (d : D) (m : M) :
    (productActionCommute M c d).app m =
    (αₗ (𝟙_ C, d) (c, 𝟙_ D) m).symm ≪≫
      (actionRight (C × D) m).mapIso (productActorExchange c d) ≪≫
      αₗ (c, 𝟙_ D) (𝟙_ C, d) m := by
  apply Iso.ext
  exact productActionCommute_hom_app M c d m
/-- The commuting action Iso is jointly natural in c, d and arbitrary noninvertible maps of M. -/
theorem productActionCommute_naturality
    {c c' : C} {d d' : D} {m m' : M}
    (f : c ⟶ c') (g : d ⟶ d') (τ : m ⟶ m') :
    (Prod.mkHom (𝟙 (𝟙_ C)) g ⊙ₗₘ (Prod.mkHom f (𝟙 (𝟙_ D)) ⊙ₗₘ τ)) ≫
        (productActionCommute M c' d').hom.app m' =
      (productActionCommute M c d).hom.app m ≫
        (Prod.mkHom f (𝟙 (𝟙_ D)) ⊙ₗₘ (Prod.mkHom (𝟙 (𝟙_ C)) g ⊙ₗₘ τ)) := by
  let fC := Prod.mkHom f (𝟙 (𝟙_ D))
  let gD := Prod.mkHom (𝟙 (𝟙_ C)) g
  have hA := actionAssocIso_inv_naturality gD fC τ
  have hX : ((gD ⊗ₘ fC) ⊙ₗₘ τ) ≫ (productActorExchange c' d').hom ⊵ₗ m' =
      (productActorExchange c d).hom ⊵ₗ m ≫ ((fC ⊗ₘ gD) ⊙ₗₘ τ) := by
    simp only [← actionHom_id, ← actionHom_comp, Category.comp_id, Category.id_comp,
      productActorExchange_naturality f g, fC, gD]
  have hB := actionAssocIso_hom_naturality fC gD τ
  have hWord := ((CommSq.mk hA).vert_comp (CommSq.mk hX)).vert_comp (CommSq.mk hB)
  simp only [productActionCommute_hom_app]
  -- The component target is the separated action object, rather than a bundled functor object.
  change (_ : (𝟙_ C, d) ⊙ₗ ((c, 𝟙_ D) ⊙ₗ m) ⟶
    (c', 𝟙_ D) ⊙ₗ ((𝟙_ C, d') ⊙ₗ m')) = _
  erw [Category.assoc, Category.assoc]
  have h := hWord.w
  repeat' erw [Category.assoc] at h
  exact h
/-- Right actor unit conjugacy uses the genuine action unit at m and at c acting on m. -/
theorem productActionCommute_unitRight_hom (c : C) (m : M) :
    (productActionCommute M c (𝟙_ D)).hom.app m ≫
      (c, 𝟙_ D) ⊴ₗ (λₗ[(C × D)] m).hom =
    (λₗ[(C × D)] ((c, 𝟙_ D) ⊙ₗ m)).hom := by
  rw [productActionCommute_hom_app, productActorExchange_unitRight]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_actionHomLeft,
    leftUnitor_actionHom, rightUnitor_inv_actionHom]
  simp only [Category.assoc]
  let x : C × D := (c, 𝟙_ D)
  -- The product unit is componentwise; this conversion only identifies its actor type.
  change ((αₗ (𝟙_ (C × D)) x m).inv ≫ (αₗ (𝟙_ (C × D)) x m).hom ≫
    (λₗ (x ⊙ₗ m)).hom ≫ x ⊴ₗ (λₗ m).inv ≫
    (αₗ x (𝟙_ (C × D)) m).inv ≫ (αₗ x (𝟙_ (C × D)) m).hom) ≫
    x ⊴ₗ (λₗ m).hom = (λₗ (x ⊙ₗ m)).hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp,
    Iso.inv_hom_id, actionHomRight_id, Category.comp_id]

/-- Left actor unit conjugacy uses the genuine action unit, without identifying it with refl. -/
theorem productActionCommute_unitLeft_hom (d : D) (m : M) :
    (productActionCommute M (𝟙_ C) d).hom.app m ≫
      (λₗ[(C × D)] ((𝟙_ C, d) ⊙ₗ m)).hom =
    (𝟙_ C, d) ⊴ₗ (λₗ[(C × D)] m).hom := by
  rw [productActionCommute_hom_app, productActorExchange_unitLeft]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_actionHomLeft,
    rightUnitor_actionHom, leftUnitor_inv_actionHom]
  simp only [Category.assoc]
  let y : C × D := (𝟙_ C, d)
  -- The product unit is componentwise; this conversion only identifies its actor type.
  change ((αₗ y (𝟙_ (C × D)) m).inv ≫ (αₗ y (𝟙_ (C × D)) m).hom ≫
    y ⊴ₗ (λₗ m).hom ≫ (λₗ (y ⊙ₗ m)).inv ≫
    (αₗ (𝟙_ (C × D)) y m).inv ≫ (αₗ (𝟙_ (C × D)) y m).hom) ≫
    (λₗ (y ⊙ₗ m)).hom = y ⊴ₗ (λₗ m).hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The right unit conjugacy as a complete Iso of endofunctors. -/
theorem productActionCommute_unitRight (c : C) :
    productActionCommute M c (𝟙_ D) ≪≫
      Functor.isoWhiskerRight (actionUnitNatIso (C × D) M) (actionLeft M (c, 𝟙_ D)) ≪≫
      Functor.leftUnitor (actionLeft M (c, 𝟙_ D)) =
    Functor.isoWhiskerLeft (actionLeft M (c, 𝟙_ D)) (actionUnitNatIso (C × D) M) ≪≫
      Functor.rightUnitor (actionLeft M (c, 𝟙_ D)) := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app, actionUnitNatIso_hom_app]
  -- Expand the actionLeft abbreviation; maps are then rewritten by public projections.
  dsimp only [actionLeft]
  erw [curriedAction_obj_map]
  repeat' erw [Category.comp_id]
  exact productActionCommute_unitRight_hom (D := D) M c m

/-- The left unit conjugacy as a complete Iso, with the opposite action order. -/
theorem productActionCommute_unitLeft (d : D) :
    productActionCommute M (𝟙_ C) d ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, d)) (actionUnitNatIso (C × D) M) ≪≫
      Functor.rightUnitor (actionLeft M (𝟙_ C, d)) =
    Functor.isoWhiskerRight (actionUnitNatIso (C × D) M) (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.leftUnitor (actionLeft M (𝟙_ C, d)) := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app, actionUnitNatIso_hom_app]
  -- Expand the actionLeft abbreviation; maps are then rewritten by public projections.
  dsimp only [actionLeft]
  erw [curriedAction_obj_map]
  repeat' erw [Category.comp_id]
  exact productActionCommute_unitLeft_hom (C := C) M d m

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
