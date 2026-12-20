/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Commute.Basic
public import TauCeti.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Action.End
/-!
# Tensor coherence of commuting product actions

The unitor exchange of the separated C and D actions needs no braiding.
The two complete tensor hexagons retain every functor associator and supply
mixed pentagons for commuting restricted actions. Their proofs transport the
product exchange through the curried action, reversing the opposite tensor order.
-/
public section
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
open CategoryTheory MonoidalCategory
open CategoryTheory.Prod
open scoped MonoidalLeftAction
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction (C × D) M]

attribute [local instance] endofunctorMonoidalCategory

/-- The native tensor comparison for the separated C-action endofunctors. -/
def productCActionTensor (c c' : C) :
    actionLeft M (c ⊗ c', 𝟙_ D) ≅
      actionLeft M (c', 𝟙_ D) ⋙ actionLeft M (c, 𝟙_ D) :=
  (Functor.Monoidal.μIso
    (Prod.sectL C (𝟙_ D) ⋙ curriedActionMop (C × D) M) c c').symm.unmop

/-- The native tensor comparison for the separated D-action endofunctors. -/
def productDActionTensor (d d' : D) :
    actionLeft M (𝟙_ C, d ⊗ d') ≅
      actionLeft M (𝟙_ C, d') ⋙ actionLeft M (𝟙_ C, d) :=
  (Functor.Monoidal.μIso
    (Prod.sectR (𝟙_ C) D ⋙ curriedActionMop (C × D) M) d d').symm.unmop

/-- The C comparison acts by the inverse section tensorator and action associator. -/
@[simp] theorem productCActionTensor_hom_app (c c' : C) (m : M) :
    (productCActionTensor (D := D) M c c').hom.app m =
      (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c').inv ⊵ₗ m ≫
        (αₗ (c, 𝟙_ D) (c', 𝟙_ D) m).hom := by
  unfold productCActionTensor
  rfl

/-- The inverse C comparison uses the inverse associator and section tensorator. -/
@[simp] theorem productCActionTensor_inv_app (c c' : C) (m : M) :
    (productCActionTensor (D := D) M c c').inv.app m =
      (αₗ (c, 𝟙_ D) (c', 𝟙_ D) m).inv ≫
        (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c').hom ⊵ₗ m := by
  unfold productCActionTensor
  rfl

/-- The D comparison acts by the inverse section tensorator and action associator. -/
@[simp] theorem productDActionTensor_hom_app (d d' : D) (m : M) :
    (productDActionTensor (C := C) M d d').hom.app m =
      (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d').inv ⊵ₗ m ≫
        (αₗ (𝟙_ C, d) (𝟙_ C, d') m).hom := by
  unfold productDActionTensor
  rfl

/-- The inverse D comparison uses the inverse associator and section tensorator. -/
@[simp] theorem productDActionTensor_inv_app (d d' : D) (m : M) :
    (productDActionTensor (C := C) M d d').inv.app m =
      (αₗ (𝟙_ C, d) (𝟙_ C, d') m).inv ≫
        (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d').hom ⊵ₗ m := by
  unfold productDActionTensor
  rfl

variable {A : Type u₄} [Category.{v₄} A] [MonoidalCategory A]

private theorem restrictedActionTensor_naturality (F : A ⥤ C × D) [F.Monoidal]
    {a a₁ b b₁ : A} {m m₁ : M} (f : a ⟶ a₁) (g : b ⟶ b₁) (τ : m ⟶ m₁) :
    (F.map (f ⊗ₘ g) ⊙ₗₘ τ) ≫
      (Functor.Monoidal.μIso F a₁ b₁).inv ⊵ₗ m₁ ≫
        (αₗ (F.obj a₁) (F.obj b₁) m₁).hom =
    (Functor.Monoidal.μIso F a b).inv ⊵ₗ m ≫ (αₗ (F.obj a) (F.obj b) m).hom ≫
      (F.map f ⊙ₗₘ (F.map g ⊙ₗₘ τ)) := by
  let := actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop (C × D) M)
  have h := actionAssocIso_hom_naturality f g τ
  -- The induced action constructor has the composite tensorator as its associator.
  have hα (x y : A) (n : M) :
      (αₗ x y n).hom =
        (Functor.Monoidal.μIso (F ⋙ curriedActionMop (C × D) M) x y).inv.unmop.app n := rfl
  rw [hα, hα] at h
  -- The curried action tensorator is the original action associator component.
  have hδ (x y : C × D) (n : M) :
      (Functor.OplaxMonoidal.δ (curriedActionMop (C × D) M) x y).unmop.app n =
        (αₗ x y n).hom := rfl
  simp only [Functor.Monoidal.μIso_inv, Functor.OplaxMonoidal.comp_δ,
    unmop_comp, NatTrans.comp_app, curriedActionMop_map_unmop_app,
    hδ] at h
  -- Reduce only the remaining induced-action object and map constructor fields.
  dsimp at h
  simpa only [actionHom_def, Category.assoc, curriedActionMop, curriedAction,
    mopFunctor, Functor.comp_obj, Functor.Monoidal.μIso_inv] using h


/-- The C tensor action comparison is jointly natural in both actors and arbitrary M maps. -/
theorem productCActionTensor_naturality {c c₁ c' c₁' : C} {m m₁ : M}
    (f : c ⟶ c₁) (f' : c' ⟶ c₁') (τ : m ⟶ m₁) :
    (Prod.mkHom (f ⊗ₘ f') (𝟙 (𝟙_ D)) ⊙ₗₘ τ) ≫
        (productCActionTensor M c₁ c₁').hom.app m₁ =
    (productCActionTensor M c c').hom.app m ≫
      (Prod.mkHom f (𝟙 (𝟙_ D)) ⊙ₗₘ (Prod.mkHom f' (𝟙 (𝟙_ D)) ⊙ₗₘ τ)) := by
  simp only [productCActionTensor_hom_app]
  -- Replace the bundled composite-functor target by its native action object.
  change (_ : (c ⊗ c', 𝟙_ D) ⊙ₗ m ⟶
    (c₁, 𝟙_ D) ⊙ₗ ((c₁', 𝟙_ D) ⊙ₗ m₁)) = _
  repeat' erw [Category.assoc]
  have h := restrictedActionTensor_naturality (M := M) (Prod.sectL C (𝟙_ D)) f f' τ
  simp only [Prod.sectL_obj, Prod.sectL_map] at h
  exact h

/-- The D tensor action comparison is jointly natural in both actors and arbitrary M maps. -/
theorem productDActionTensor_naturality {d d₁ d' d₁' : D} {m m₁ : M}
    (g : d ⟶ d₁) (g' : d' ⟶ d₁') (τ : m ⟶ m₁) :
    (Prod.mkHom (𝟙 (𝟙_ C)) (g ⊗ₘ g') ⊙ₗₘ τ) ≫
        (productDActionTensor M d₁ d₁').hom.app m₁ =
    (productDActionTensor M d d').hom.app m ≫
      (Prod.mkHom (𝟙 (𝟙_ C)) g ⊙ₗₘ (Prod.mkHom (𝟙 (𝟙_ C)) g' ⊙ₗₘ τ)) := by
  simp only [productDActionTensor_hom_app]
  -- Replace the bundled composite-functor target by its native action object.
  change (_ : (𝟙_ C, d ⊗ d') ⊙ₗ m ⟶
    (𝟙_ C, d₁) ⊙ₗ ((𝟙_ C, d₁') ⊙ₗ m₁)) = _
  repeat' erw [Category.assoc]
  have h := restrictedActionTensor_naturality (M := M) (Prod.sectR (𝟙_ C) D) g g' τ
  simp only [Prod.sectR_obj, Prod.sectR_map] at h
  exact h

private theorem mappedActorExchange_action (c : C) (d : D) :
    mappedActorExchange (curriedActionMop (C × D) M) c d =
      (productActionCommute M c d).mop := by
  apply Iso.ext
  apply Quiver.Hom.unmop_inj
  apply NatTrans.ext
  funext m
  -- Both constructors map the actor exchange through the curried action component.
  change _ = (productActionCommute M c d).hom.app m
  rw [productActionCommute_hom_app]
  simp only [mappedActorExchange_hom, unmop_comp, NatTrans.comp_app,
    curriedActionMop_map_unmop_app]
  rfl

private theorem sectionCActionTensor_mop (c c' : C) :
    (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ curriedActionMop (C × D) M) c c').symm =
      (productCActionTensor (D := D) M c c').mop := rfl

private theorem sectionDActionTensor_mop (d d' : D) :
    (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ curriedActionMop (C × D) M) d d').symm =
      (productDActionTensor (C := C) M d d').mop := rfl


-- Normalize the two genuinely different mapped pastings together. The shared
-- conversion uses Mathlib's opposite projections; only the actionLeft abbreviation
-- remains to identify the named action endofunctors with curried-action objects.
private theorem productActionCommute_tensor_pastings (c c' : C) (d d' : D) :
    (productActionCommute M (c ⊗ c') d ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, d)) (productCActionTensor M c c') =
    Functor.isoWhiskerRight (productCActionTensor M c c') (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.associator (actionLeft M (c', 𝟙_ D)) (actionLeft M (c, 𝟙_ D))
        (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (c', 𝟙_ D)) (productActionCommute M c d) ≪≫
      (Functor.associator (actionLeft M (c', 𝟙_ D)) (actionLeft M (𝟙_ C, d))
        (actionLeft M (c, 𝟙_ D))).symm ≪≫
      Functor.isoWhiskerRight (productActionCommute M c' d) (actionLeft M (c, 𝟙_ D)) ≪≫
      Functor.associator (actionLeft M (𝟙_ C, d)) (actionLeft M (c', 𝟙_ D))
        (actionLeft M (c, 𝟙_ D))) ∧
    (productActionCommute M c (d ⊗ d') ≪≫
      Functor.isoWhiskerRight (productDActionTensor M d d') (actionLeft M (c, 𝟙_ D)) =
    Functor.isoWhiskerLeft (actionLeft M (c, 𝟙_ D)) (productDActionTensor M d d') ≪≫
      (Functor.associator (actionLeft M (c, 𝟙_ D)) (actionLeft M (𝟙_ C, d'))
        (actionLeft M (𝟙_ C, d))).symm ≪≫
      Functor.isoWhiskerRight (productActionCommute M c d') (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.associator (actionLeft M (𝟙_ C, d')) (actionLeft M (c, 𝟙_ D))
        (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, d')) (productActionCommute M c d) ≪≫
      (Functor.associator (actionLeft M (𝟙_ C, d')) (actionLeft M (𝟙_ C, d))
        (actionLeft M (c, 𝟙_ D))).symm) := by
  have hC := productActorExchange_mapped_tensorC (curriedActionMop (C × D) M) c c' d
  have hD := productActorExchange_mapped_tensorD (curriedActionMop (C × D) M) c d d'
  simp only [mappedActorExchange_action, sectionCActionTensor_mop,
    sectionDActionTensor_mop] at hC hD
  simp only [curriedActionMop, Functor.comp_obj, mopFunctor,
    endofunctor_mop_tensor_id_left, endofunctor_mop_tensor_id_right] at hC hD
  have components (m : M) := And.intro
    (congrArg (fun I => I.hom.unmop.app m) hC)
    (congrArg (fun I => I.hom.unmop.app m) hD)
  -- Interpret the two opposite pastings in M before proving equality of natural maps.
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.mop, Functor.mapIso_hom, mopFunctor,
    unmop_comp, Quiver.Hom.unmop_mop, unmop_hom_associator,
    unmop_inv_associator, endofunctor_associator, NatTrans.comp_app, unmop_tensorObj,
    MonoidalOpposite.unmop_mop, endofunctorMonoidalCategory_tensorObj_obj,
    Prod.sectL_obj, Prod.sectR_obj] at components
  constructor <;> apply Iso.ext <;> apply NatTrans.ext <;> funext m
  · simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    -- The target of the bundled functor composite is this native action object.
    change (_ : (𝟙_ C, d) ⊙ₗ ((c ⊗ c', 𝟙_ D) ⊙ₗ m) ⟶
      (c, 𝟙_ D) ⊙ₗ ((c', 𝟙_ D) ⊙ₗ ((𝟙_ C, d) ⊙ₗ m))) = _
    simpa only [actionLeft, curriedAction, Functor.comp_obj,
      Prod.sectL_obj, Prod.sectR_obj] using (components m).1
  · simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    -- The target of the bundled functor composite is this native action object.
    change (_ : (𝟙_ C, d ⊗ d') ⊙ₗ ((c, 𝟙_ D) ⊙ₗ m) ⟶
      (c, 𝟙_ D) ⊙ₗ ((𝟙_ C, d) ⊙ₗ ((𝟙_ C, d') ⊙ₗ m))) = _
    simpa only [actionLeft, curriedAction, Functor.comp_obj,
      Prod.sectL_obj, Prod.sectR_obj] using (components m).2

/-- The complete C-tensor commuting action hexagon, with every functor associator retained. -/
theorem productActionCommute_tensorC (c c' : C) (d : D) :
    productActionCommute M (c ⊗ c') d ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, d)) (productCActionTensor M c c') =
    Functor.isoWhiskerRight (productCActionTensor M c c') (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.associator (actionLeft M (c', 𝟙_ D)) (actionLeft M (c, 𝟙_ D))
        (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (c', 𝟙_ D)) (productActionCommute M c d) ≪≫
      (Functor.associator (actionLeft M (c', 𝟙_ D)) (actionLeft M (𝟙_ C, d))
        (actionLeft M (c, 𝟙_ D))).symm ≪≫
      Functor.isoWhiskerRight (productActionCommute M c' d) (actionLeft M (c, 𝟙_ D)) ≪≫
      Functor.associator (actionLeft M (𝟙_ C, d)) (actionLeft M (c', 𝟙_ D))
        (actionLeft M (c, 𝟙_ D)) := by
  exact (productActionCommute_tensor_pastings M c c' d d).1

/-- The complete D-tensor commuting action hexagon, in the opposite tensor order. -/
theorem productActionCommute_tensorD (c : C) (d d' : D) :
    productActionCommute M c (d ⊗ d') ≪≫
      Functor.isoWhiskerRight (productDActionTensor M d d') (actionLeft M (c, 𝟙_ D)) =
    Functor.isoWhiskerLeft (actionLeft M (c, 𝟙_ D)) (productDActionTensor M d d') ≪≫
      (Functor.associator (actionLeft M (c, 𝟙_ D)) (actionLeft M (𝟙_ C, d'))
        (actionLeft M (𝟙_ C, d))).symm ≪≫
      Functor.isoWhiskerRight (productActionCommute M c d') (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.associator (actionLeft M (𝟙_ C, d')) (actionLeft M (c, 𝟙_ D))
        (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, d')) (productActionCommute M c d) ≪≫
      (Functor.associator (actionLeft M (𝟙_ C, d')) (actionLeft M (𝟙_ C, d))
        (actionLeft M (c, 𝟙_ D))).symm := by
  exact (productActionCommute_tensor_pastings M c c d d').2

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
