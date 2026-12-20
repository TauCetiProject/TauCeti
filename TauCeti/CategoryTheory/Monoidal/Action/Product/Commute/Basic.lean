/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Coherence
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.CommSq
/-! # Commuting endofunctors from a product monoidal action -/
public section
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction (C × D) M]

/-- Product actor exchange is natural in both actors, with the native tensor order. -/
@[expose] def productActorExchangeNatIso :
    (tensorUnitLeft C).prod (tensorUnitRight D) ≅
      (tensorUnitRight C).prod (tensorUnitLeft D) :=
  (NatIso.prod (leftUnitorNatIso C) (rightUnitorNatIso D)) ≪≫
    (NatIso.prod (rightUnitorNatIso C) (leftUnitorNatIso D)).symm

/-- The two separated product actors exchange through the natural unitor comparison. -/
@[expose] def productActorExchange (c : C) (d : D) :
    ((𝟙_ C, d) : C × D) ⊗ (c, 𝟙_ D) ≅ (c, 𝟙_ D) ⊗ (𝟙_ C, d) :=
  productActorExchangeNatIso.app (c, d)

/-- The separated product action endofunctors commute. The first action acts
inside the second; no braiding on either monoidal category is required. -/
@[expose] def productActionCommute (c : C) (d : D) :
    actionLeft M (c, 𝟙_ D) ⋙ actionLeft M (𝟙_ C, d) ≅
      actionLeft M (𝟙_ C, d) ⋙ actionLeft M (c, 𝟙_ D) :=
  (actionLeftTensorIso M (𝟙_ C, d) (c, 𝟙_ D)).symm ≪≫
    (curriedAction (C × D) M).mapIso (productActorExchange c d) ≪≫
    actionLeftTensorIso M (c, 𝟙_ D) (𝟙_ C, d)

/-- Actor exchange is natural in both product coordinates, in the actual tensor order. -/
theorem productActorExchange_naturality
    {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d') :
    ((Prod.mkHom (𝟙 (𝟙_ C)) g) ⊗ₘ (Prod.mkHom f (𝟙 (𝟙_ D)))) ≫
        (productActorExchange c' d').hom =
      (productActorExchange c d).hom ≫
        ((Prod.mkHom f (𝟙 (𝟙_ D))) ⊗ₘ (Prod.mkHom (𝟙 (𝟙_ C)) g)) := by
  simpa [productActorExchange, tensorHom_def] using
    (productActorExchangeNatIso (C := C) (D := D)).hom.naturality (Prod.mkHom f g)

/-- The full commuting map retains its two native action associators and product exchange. -/
theorem productActionCommute_hom_app (c : C) (d : D) (m : M) :
    (productActionCommute M c d).hom.app m =
    (αₗ (𝟙_ C, d) (c, 𝟙_ D) m).inv ≫
      (productActorExchange c d).hom ⊵ₗ m ≫ (αₗ (c, 𝟙_ D) (𝟙_ C, d) m).hom := by
  simp only [productActionCommute, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.mapIso_hom, actionLeftTensorIso_inv_app, actionLeftTensorIso_hom_app,
    curriedAction_map_app]
  rfl

/-- The commuting Iso keeps the full action associator and genuine product unitors. -/
theorem productActionCommute_app (c : C) (d : D) (m : M) :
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
  change (gD ⊙ₗₘ (fC ⊙ₗₘ τ)) ≫
    ((αₗ (𝟙_ C, d') (c', 𝟙_ D) m').inv ≫
      (productActorExchange c' d').hom ⊵ₗ m' ≫
      (αₗ (c', 𝟙_ D) (𝟙_ C, d') m').hom) =
    ((αₗ (𝟙_ C, d) (c, 𝟙_ D) m).inv ≫
      (productActorExchange c d).hom ⊵ₗ m ≫
      (αₗ (c, 𝟙_ D) (𝟙_ C, d) m).hom) ≫ (fC ⊙ₗₘ (gD ⊙ₗₘ τ))
  simpa only [Category.assoc] using hWord.w
private theorem productActorExchange_unitRight (c : C) :
    productActorExchange c (𝟙_ D) =
      (λ_ ((c, 𝟙_ D) : C × D)) ≪≫ (ρ_ ((c, 𝟙_ D) : C × D)).symm := by
  unfold productActorExchange
  change (Iso.prod (λ_ c) (ρ_ (𝟙_ D))) ≪≫ (Iso.prod (ρ_ c) (λ_ (𝟙_ D))).symm =
    (Iso.prod (λ_ c) (λ_ (𝟙_ D))) ≪≫ (Iso.prod (ρ_ c) (ρ_ (𝟙_ D))).symm
  rw [show λ_ (𝟙_ D) = ρ_ (𝟙_ D) from Iso.ext unitors_equal]

private theorem productActorExchange_unitLeft (d : D) :
    productActorExchange (𝟙_ C) d =
      (ρ_ ((𝟙_ C, d) : C × D)) ≪≫ (λ_ ((𝟙_ C, d) : C × D)).symm := by
  unfold productActorExchange
  change (Iso.prod (λ_ (𝟙_ C)) (ρ_ d)) ≪≫ (Iso.prod (ρ_ (𝟙_ C)) (λ_ d)).symm =
    (Iso.prod (ρ_ (𝟙_ C)) (ρ_ d)) ≪≫ (Iso.prod (λ_ (𝟙_ C)) (λ_ d)).symm
  rw [show λ_ (𝟙_ C) = ρ_ (𝟙_ C) from Iso.ext unitors_equal]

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
  change (productActionCommute M c (𝟙_ D)).hom.app m ≫
    ((c, 𝟙_ D) ⊴ₗ (λₗ[(C × D)] m).hom) ≫ 𝟙 ((c, 𝟙_ D) ⊙ₗ m) =
    (λₗ[(C × D)] ((c, 𝟙_ D) ⊙ₗ m)).hom ≫ 𝟙 ((c, 𝟙_ D) ⊙ₗ m)
  have h := productActionCommute_unitRight_hom (D := D) M c m
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun z => z ≫ 𝟙 ((c, 𝟙_ D) ⊙ₗ m)) h)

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
  change (productActionCommute M (𝟙_ C) d).hom.app m ≫
    (λₗ[(C × D)] ((𝟙_ C, d) ⊙ₗ m)).hom ≫ 𝟙 ((𝟙_ C, d) ⊙ₗ m) =
    (𝟙_ C, d) ⊴ₗ (λₗ[(C × D)] m).hom ≫ 𝟙 ((𝟙_ C, d) ⊙ₗ m)
  have h := productActionCommute_unitLeft_hom (C := C) M d m
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun z => z ≫ 𝟙 ((𝟙_ C, d) ⊙ₗ m)) h)
end CategoryTheory.MonoidalCategory.MonoidalLeftAction
