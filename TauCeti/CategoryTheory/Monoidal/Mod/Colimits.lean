/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
public import TauCeti.CategoryTheory.Monoidal.Opposite.Linear
public import TauCeti.CategoryTheory.Monoidal.Action.Colimits

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import Mathlib.CategoryTheory.Limits.Creates

/-!
# Colimits of internal module objects

If the action of a fixed monoid object preserves colimits of a given shape, the
forgetful functor from its modules creates these colimits. The action on the
underlying colimit is induced by the actions on the objects of the diagram.
Thus colimits of modules can be computed in the ambient category.

## Main results

* `CategoryTheory.Mod.isColimitOfForget`: a module cocone is colimiting whenever its
  underlying cocone is colimiting and its acted-on injections are jointly epic.
* `CategoryTheory.Mod.actionHomRight_ι_hom_ext`,
  `CategoryTheory.Mod.isColimitOfForgetOfPreserves`, and
  `CategoryTheory.Mod.forgetReflectsColimit`: colimit reflection when the action
  preserves the underlying colimit.
* `CategoryTheory.Mod.ColimitConstruction`: explicit construction of the induced module
  structure, lifted cocone, and colimit witness preserving the underlying carrier.
* `CategoryTheory.Mod.forgetCreatesColimit`,
  `CategoryTheory.Mod.forgetCreatesColimitsOfShape`,
  `CategoryTheory.Mod.forgetCreatesColimits`,
  `CategoryTheory.Mod.hasColimitsOfShape`, and `CategoryTheory.Mod.hasColimitsOfSize`:
  colimit creation and inheritance for internal module objects.
* `CategoryTheory.IsPushout.modObj`: compatible actions on `X`, `Y` and `U` induce an action on the
  pushout of `X ← U → Y`. It is the only action for which the two coprojections are equivariant
  (`CategoryTheory.IsPushout.isModHom_inl`, `CategoryTheory.IsPushout.isModHom_inr`,
  `CategoryTheory.IsPushout.eq_modObj`), and a morphism out of the pushout is equivariant if and
  only if its composites with the coprojections are (`CategoryTheory.IsPushout.isModHom_iff`).

The construction follows `Monad.ForgetCreatesColimits` in Mathlib's
`CategoryTheory/Monad/Limits`, using the native monoidal-action and module APIs.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Mod

open Limits MonoidalCategory CategoryTheory.MonObj MonoidalLeftAction
open scoped MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
  {A : C} [MonObj A]

section Diagram

variable {J : Type u₃} [Category.{v₃} J] (F : J ⥤ Mod D A)

/-- A module cocone is colimiting whenever its underlying cocone is colimiting and
the acted-on injections `A ⊴ₗ (c.ι.app j).hom` are jointly epic. -/
def isColimitOfForget (c : Cocone F) (hc : IsColimit ((forget A).mapCocone c))
    (h : ∀ {Z : D} {f g : A ⊙ₗ c.pt.X ⟶ Z},
      (∀ j, A ⊴ₗ (c.ι.app j).hom ≫ f = A ⊴ₗ (c.ι.app j).hom ≫ g) → f = g) :
    IsColimit c :=
  IsColimit.ofFaithful (forget A) hc
    (fun s ↦
      let l : c.pt.X ⟶ s.pt.X := hc.desc ((forget A).mapCocone s)
      Hom.mk' l (h fun j ↦ by
        have hl : (c.ι.app j).hom ≫ l = (s.ι.app j).hom := hc.fac ((forget A).mapCocone s) j
        rw [← IsModHom.smul_hom_assoc, hl, ← actionHomRight_comp_assoc, hl, IsModHom.smul_hom]))
    (fun _ ↦ rfl)

/-- The universal descent is the descent of the underlying colimiting cocone. -/
@[simp]
theorem isColimitOfForget_desc_hom (c : Cocone F) (hc : IsColimit ((forget A).mapCocone c))
    (h : ∀ {Z : D} {f g : A ⊙ₗ c.pt.X ⟶ Z},
      (∀ j, A ⊴ₗ (c.ι.app j).hom ≫ f = A ⊴ₗ (c.ι.app j).hom ≫ g) → f = g)
    (s : Cocone F) :
    ((isColimitOfForget F c hc h).desc s).hom = hc.desc ((forget A).mapCocone s) := (rfl)

variable [PreservesColimit (F ⋙ forget A) (actionLeft D A)]

/-- If the monoid's action preserves the colimit of the underlying diagram, then the acted-on
injections of any cocone colimiting in `D` are jointly epic. -/
theorem actionHomRight_ι_hom_ext (c : Cocone F) (hc : IsColimit ((forget A).mapCocone c))
    {Z : D} {f g : A ⊙ₗ c.pt.X ⟶ Z}
    (h : ∀ j, A ⊴ₗ (c.ι.app j).hom ≫ f = A ⊴ₗ (c.ι.app j).hom ≫ g) : f = g :=
  (isColimitOfPreserves (actionLeft D A) hc).hom_ext fun j ↦ by
    dsimp only [Functor.mapCocone_ι_app, Functor.comp_obj, forget_obj, forget_map,
      curriedAction_obj_obj, curriedAction_obj_map]
    exact h j

/-- A module cocone is colimiting whenever its underlying cocone is colimiting and
the monoid's action preserves the colimit of the underlying diagram. -/
def isColimitOfForgetOfPreserves (c : Cocone F) (hc : IsColimit ((forget A).mapCocone c)) :
    IsColimit c :=
  isColimitOfForget F c hc (actionHomRight_ι_hom_ext F c hc)

/-- The universal descent of `isColimitOfForgetOfPreserves` is the descent of the underlying
colimiting cocone. -/
@[simp]
theorem isColimitOfForgetOfPreserves_desc_hom (c : Cocone F)
    (hc : IsColimit ((forget A).mapCocone c)) (s : Cocone F) :
    ((isColimitOfForgetOfPreserves F c hc).desc s).hom = hc.desc ((forget A).mapCocone s) :=
  (rfl)

/-- The forgetful functor reflects a diagram's colimit whenever the monoid's action
preserves the colimit of the underlying diagram. -/
instance forgetReflectsColimit : ReflectsColimit F (forget (D := D) A) where
  reflects hc := ⟨isColimitOfForgetOfPreserves F _ hc⟩

namespace ColimitConstruction

variable (c : Cocone (F ⋙ forget A)) (hc : IsColimit c)

/-- The cocone whose descent supplies the action on the underlying colimit. -/
private def actionCocone : Cocone ((F ⋙ forget A) ⋙ actionLeft D A) where
  pt := c.pt
  ι :=
    { app := fun j ↦ γ[A, (F.obj j).X] ≫ c.ι.app j
      naturality := fun i j f ↦ by
        dsimp only [Functor.comp_map, forget_map, curriedAction_obj_map, Functor.const_obj_map]
        let p (k : J) : (F.obj k).X ⟶ c.pt := c.ι.app k
        have hw : (F.map f).hom ≫ p j = p i := c.w f
        -- `actionLeft D A` is `(curriedAction C D).obj A` and `(forget A).map (F.map f)` is
        -- `(F.map f).hom`, reducing the mapped morphism to `A ⊴ₗ (F.map f).hom`.
        calc
          A ⊴ₗ (F.map f).hom ≫ γ[A, (F.obj j).X] ≫ p j
            = γ[A, (F.obj i).X] ≫ (F.map f).hom ≫ p j := by rw [← IsModHom.smul_hom_assoc]
          _ = (γ[A, (F.obj i).X] ≫ p i) ≫ 𝟙 c.pt := by rw [hw, Category.comp_id] }

/-- The action map induced on the point of an underlying colimiting cocone. -/
noncomputable def actionMap : A ⊙ₗ c.pt ⟶ c.pt :=
  (isColimitOfPreserves (actionLeft D A) hc).desc (actionCocone F c)

/-- Each injection intertwines the induced action map. -/
@[reassoc (attr := simp)]
theorem actionMap_ι (j : J) :
    A ⊴ₗ c.ι.app j ≫ actionMap F c hc = γ[A, (F.obj j).X] ≫ c.ι.app j :=
  (isColimitOfPreserves (actionLeft D A) hc).fac (actionCocone F c) j

/-- The induced action map is unital, without iterated preservation. -/
@[reassoc (attr := simp)]
theorem one_actionMap :
    η ⊵ₗ c.pt ≫ actionMap F c hc = (λₗ c.pt).hom := by
  rw [← cancel_epi (λₗ c.pt).inv]
  refine hc.hom_ext fun j ↦ ?_
  let p : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hp : A ⊴ₗ p ≫ actionMap F c hc = γ ≫ p := actionMap_ι F c hc j
  calc
    p ≫ (λₗ c.pt).inv ≫ η ⊵ₗ c.pt ≫ actionMap F c hc
      = (λₗ (F.obj j).X).inv ≫ (𝟙_ C) ⊴ₗ p ≫ η ⊵ₗ c.pt ≫ actionMap F c hc :=
        (actionUnitIso_inv_naturality_assoc p _).symm
    _ = (λₗ (F.obj j).X).inv ≫ η ⊵ₗ (F.obj j).X ≫ A ⊴ₗ p ≫ actionMap F c hc := by
        rw [action_exchange_assoc]
    _ = (λₗ (F.obj j).X).inv ≫ η ⊵ₗ (F.obj j).X ≫ γ[A, (F.obj j).X] ≫ p := by
        rw [hp]
    _ = p ≫ (λₗ c.pt).inv ≫ (λₗ c.pt).hom := by
        simp [ModObj.one_smul_assoc]

variable [PreservesColimit ((F ⋙ forget A) ⋙ actionLeft D A) (actionLeft D A)]

/-- The module structure on the point of an underlying colimiting cocone. -/
@[instance_reducible]
noncomputable def action : ModObj A c.pt where
  smul := actionMap F c hc
  one_smul := one_actionMap F c hc
  mul_smul := by
    rw [← Iso.inv_comp_eq]
    refine (isColimitOfPreserves (actionLeft D A)
      (isColimitOfPreserves (actionLeft D A) hc)).hom_ext fun j ↦ ?_
    dsimp only [Functor.mapCocone_ι_app, curriedAction_obj_map]
    let p : (F.obj j).X ⟶ c.pt := c.ι.app j
    have hp : A ⊴ₗ p ≫ actionMap F c hc = γ ≫ p := actionMap_ι F c hc j
    -- `actionLeft D A` is `(curriedAction C D).obj A`, reducing the iterated mapped injection
    -- `(actionLeft D A).map ((actionLeft D A).map (c.ι.app j))` to `A ⊴ₗ A ⊴ₗ p`.
    calc
      A ⊴ₗ A ⊴ₗ p ≫ (αₗ A A c.pt).inv ≫ μ ⊵ₗ c.pt ≫ actionMap F c hc
        = (αₗ A A (F.obj j).X).inv ≫ (A ⊗ A) ⊴ₗ p ≫ μ ⊵ₗ c.pt ≫ actionMap F c hc := by
          simp [tensor_actionHomRight]
      _ = (αₗ A A (F.obj j).X).inv ≫ μ ⊵ₗ (F.obj j).X ≫ A ⊴ₗ p ≫ actionMap F c hc := by
          rw [action_exchange_assoc]
      _ = (αₗ A A (F.obj j).X).inv ≫ μ ⊵ₗ (F.obj j).X ≫ γ[A, (F.obj j).X] ≫ p := by
          rw [hp]
      _ = A ⊴ₗ A ⊴ₗ p ≫ A ⊴ₗ actionMap F c hc ≫ actionMap F c hc := by
          simp [ModObj.mul_smul_assoc, ← actionHomRight_comp_assoc, hp]

/-- The smul projection of the induced module structure is its induced action map. -/
@[simp]
theorem action_smul : (action F c hc).smul = actionMap F c hc := (rfl)

/-- The induced action map respects multiplication, by the induced module structure. -/
@[reassoc (attr := simp)]
theorem actionMap_mul_smul :
    μ ⊵ₗ c.pt ≫ actionMap F c hc =
      (αₗ A A c.pt).hom ≫ A ⊴ₗ actionMap F c hc ≫ actionMap F c hc :=
  (action F c hc).mul_smul

/-- Each underlying injection is equivariant for the induced action. -/
@[reassoc]
theorem ι_action_smul (j : J) :
    letI := action F c hc
    A ⊴ₗ c.ι.app j ≫ γ[A, c.pt] = γ[A, (F.obj j).X] ≫ c.ι.app j :=
  actionMap_ι F c hc j

/-- The module cocone lifted from an underlying colimiting cocone. -/
noncomputable def cocone : Cocone F where
  pt := { X := c.pt, mod := action F c hc }
  ι :=
    { app := fun j ↦ Hom.mk' (c.ι.app j) (ι_action_smul F c hc j).symm
      naturality := fun i j f ↦ hom_ext _ _ (by
        dsimp only [comp_hom', Hom.mk'_hom, Functor.const_obj_obj, Functor.const_obj_map,
          id_hom']
        -- `(F ⋙ forget A).map f` is `(F.map f).hom` by `Functor.comp_map` and `forget_map`.
        have hw : (F.map f).hom ≫ c.ι.app j = c.ι.app i := c.w f
        exact hw.trans (Category.comp_id _).symm) }

/-- The point of the lifted cocone is `c.pt` equipped with the induced action `action F c hc`. -/
theorem cocone_pt : (cocone F c hc).pt = { X := c.pt, mod := action F c hc } := (rfl)

/-- The underlying object of the lifted cocone is the specified colimit object. -/
theorem cocone_pt_X : (cocone F c hc).pt.X = c.pt := (rfl)

/-- The lifted injections recover the specified injections after carrier transport. -/
@[reassoc (attr := simp)]
theorem cocone_ι_hom (j : J) :
    ((cocone F c hc).ι.app j).hom ≫ eqToHom (cocone_pt_X F c hc) = c.ι.app j := by
  -- The reflexive carrier equality reduces `eqToHom` to the identity, and unfolding `cocone`
  -- and `Hom.mk'` reduces the injection's `hom` projection to `c.ι.app j`.
  exact Category.comp_id (c.ι.app j)

/-- Forgetting the lifted cocone recovers the specified underlying cocone. -/
noncomputable def forgetCoconeIso : (forget A).mapCocone (cocone F c hc) ≅ c :=
  Cocone.ext (Iso.refl _) fun j ↦ by
    dsimp only [Functor.mapCocone_ι_app, forget_map, Iso.refl_hom]
    -- `eqToHom (cocone_pt_X F c hc)` reduces to `𝟙 c.pt` by `eqToHom_refl`.
    exact cocone_ι_hom F c hc j

/-- The forward map of `forgetCoconeIso` is the carrier transport. -/
@[simp]
theorem forgetCoconeIso_hom_hom :
    (forgetCoconeIso F c hc).hom.hom = eqToHom (cocone_pt_X F c hc) := (rfl)

/-- The inverse map of `forgetCoconeIso` is the inverse carrier transport. -/
@[simp]
theorem forgetCoconeIso_inv_hom :
    (forgetCoconeIso F c hc).inv.hom = eqToHom (cocone_pt_X F c hc).symm := (rfl)

/-- The cocone lifted from an underlying colimit is itself a colimit. -/
noncomputable def isColimit : IsColimit (cocone F c hc) :=
  isColimitOfForgetOfPreserves F _ (hc.ofIsoColimit (forgetCoconeIso F c hc).symm)

/-- The universal descent of the lifted colimit agrees with the underlying descent after
carrier transport. -/
@[simp]
theorem isColimit_desc_hom (s : Cocone F) :
    ((isColimit F c hc).desc s).hom =
      eqToHom (cocone_pt_X F c hc) ≫ hc.desc ((forget A).mapCocone s) := (rfl)

end ColimitConstruction

/-- The forgetful functor creates a diagram's colimit when the action preserves
both its underlying colimit and the colimit of the diagram acted on once. -/
noncomputable instance forgetCreatesColimit
    [PreservesColimit ((F ⋙ forget A) ⋙ actionLeft D A) (actionLeft D A)] :
    CreatesColimit F (forget (D := D) A) where
  lifts := fun c hc ↦
    { liftedCocone := ColimitConstruction.cocone F c hc
      validLift := ColimitConstruction.forgetCoconeIso F c hc }

end Diagram

section Shape

variable {J : Type u₃} [Category.{v₃} J] [PreservesColimitsOfShape J (actionLeft D A)]

/-- The forgetful functor creates colimits preserved by the monoid's action. -/
noncomputable instance forgetCreatesColimitsOfShape :
    CreatesColimitsOfShape J (forget (D := D) A) where
  CreatesColimit := inferInstance

/-- Module objects inherit colimits preserved by the monoid's action. -/
instance hasColimitsOfShape [HasColimitsOfShape J D] :
    HasColimitsOfShape J (Mod D A) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget A)

end Shape

section Size

variable [PreservesColimitsOfSize.{v₃, u₃} (actionLeft D A)]

/-- The forgetful functor creates colimits of any size preserved by the action. -/
noncomputable instance forgetCreatesColimits :
    CreatesColimitsOfSize.{v₃, u₃} (forget (D := D) A) where
  CreatesColimitsOfShape := inferInstance

/-- Modules inherit colimits of any size existing in the ambient category and preserved
by the monoid's action. -/
instance hasColimitsOfSize [HasColimitsOfSize.{v₃, u₃} D] :
    HasColimitsOfSize.{v₃, u₃} (Mod D A) :=
  hasColimits_of_hasColimits_createsColimits (forget A)

end Size

end CategoryTheory.Mod

/-! ## Actions on pushouts -/

namespace CategoryTheory.IsPushout

open Limits MonoidalCategory MonoidalLeftAction
open scoped ModObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] (A : C) [MonObj A]
  {U X Y P : D} [ModObj A U] [ModObj A X] [ModObj A Y]
  {f : U ⟶ X} {g : U ⟶ Y} {i : X ⟶ P} {j : Y ⟶ P} [IsModHom A f] [IsModHom A g]

variable (f g) in
/-- The span `X ← U → Y` of objects with an action of `A`. -/
private def modSpan : WalkingSpan ⥤ Mod D A :=
  span (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨U⟩) ⟨f⟩ ⟨g⟩

variable (f g) in
private def modSpanCompForgetIso : modSpan A f g ⋙ Mod.forget A ≅ span f g :=
  spanCompIso _ _ _

variable (h : IsPushout f g i j)

private noncomputable def isColimitModSpanCocone :
    IsColimit ((Cocone.precompose (modSpanCompForgetIso A f g).hom).obj h.cocone) :=
  (IsColimit.precomposeHomEquiv (modSpanCompForgetIso A f g) _).symm h.isColimit

variable [PreservesColimit (span f g) (actionLeft D A)]

private instance preservesColimit_modSpan :
    PreservesColimit (modSpan A f g ⋙ Mod.forget A) (actionLeft D A) :=
  preservesColimit_of_iso_diagram _ (modSpanCompForgetIso A f g).symm

variable [PreservesColimit (span (A ⊴ₗ f) (A ⊴ₗ g)) (actionLeft D A)]

private instance preservesColimit_modSpan_actionLeft :
    PreservesColimit ((modSpan A f g ⋙ Mod.forget A) ⋙ actionLeft D A) (actionLeft D A) :=
  have : PreservesColimit (span ((actionLeft D A).map f) ((actionLeft D A).map g))
    (actionLeft D A) := ‹_›
  preservesColimit_of_iso_diagram _ (Functor.isoWhiskerRight (modSpanCompForgetIso A f g) _ ≪≫
    spanCompIso (actionLeft D A) f g).symm

/-- **Actions on pushouts.** Let `P` be the pushout of `X ← U → Y`, and let `A` act on `X`, `Y` and
`U` such that `U ⟶ X` and `U ⟶ Y` are equivariant. If the action of `A` preserves this pushout and
the pushout obtained by acting on it once, then `A` acts on `P`. The action is characterized by the
equivariance of the two coprojections (`CategoryTheory.IsPushout.eq_modObj`). -/
@[instance_reducible]
noncomputable def modObj : ModObj A P :=
  Mod.ColimitConstruction.action _ _ (h.isColimitModSpanCocone A)

/-- The first coprojection is equivariant for the action on a pushout. -/
theorem isModHom_inl : letI := h.modObj A; IsModHom A i := by
  let := h.modObj A
  -- The component of `modSpanCompForgetIso` at each vertex is an identity, and the leg of
  -- `h.cocone` at the left vertex is `i`.
  have hi : ((Cocone.precompose (modSpanCompForgetIso A f g).hom).obj h.cocone).ι.app
      WalkingSpan.left = i := Category.id_comp i
  have := Mod.ColimitConstruction.ι_action_smul _ _ (h.isColimitModSpanCocone A) WalkingSpan.left
  rw [hi] at this
  exact ⟨this.symm⟩

/-- The second coprojection is equivariant for the action on a pushout. -/
theorem isModHom_inr : letI := h.modObj A; IsModHom A j := by
  let := h.modObj A
  -- As in `isModHom_inl`; the leg of `h.cocone` at the right vertex is `j`.
  have hj : ((Cocone.precompose (modSpanCompForgetIso A f g).hom).obj h.cocone).ι.app
      WalkingSpan.right = j := Category.id_comp j
  have := Mod.ColimitConstruction.ι_action_smul _ _ (h.isColimitModSpanCocone A) WalkingSpan.right
  rw [hj] at this
  exact ⟨this.symm⟩

/-- An action on a pushout for which the two coprojections are equivariant is `h.modObj A`. -/
theorem eq_modObj (m : ModObj A P) (hi : letI := m; IsModHom A i) (hj : letI := m; IsModHom A j) :
    m = h.modObj A := by
  have hA : IsPushout (A ⊴ₗ f) (A ⊴ₗ g) (A ⊴ₗ i) (A ⊴ₗ j) := h.map (actionLeft D A)
  have hs : m.smul = (h.modObj A).smul :=
    hA.hom_ext (hi.smul_hom.symm.trans (h.isModHom_inl A).smul_hom)
      (hj.smul_hom.symm.trans (h.isModHom_inr A).smul_hom)
  generalize h.modObj A = m' at hs
  cases m
  cases m'
  congr

/-- A morphism out of a pushout is equivariant for `h.modObj A` if and only if its composites with
the two coprojections are equivariant. -/
theorem isModHom_iff {Z : D} [ModObj A Z] (t : P ⟶ Z) :
    letI := h.modObj A
    IsModHom A t ↔ IsModHom A (i ≫ t) ∧ IsModHom A (j ≫ t) := by
  let := h.modObj A
  have := h.isModHom_inl A
  have := h.isModHom_inr A
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hi, hj⟩ ↦ ⟨?_⟩⟩
  have hA : IsPushout (A ⊴ₗ f) (A ⊴ₗ g) (A ⊴ₗ i) (A ⊴ₗ j) := h.map (actionLeft D A)
  refine hA.hom_ext ?_ ?_
  · rw [← IsModHom.smul_hom_assoc, hi.smul_hom, actionHomRight_comp_assoc]
  · rw [← IsModHom.smul_hom_assoc, hj.smul_hom, actionHomRight_comp_assoc]

/-- The morphism out of a pushout induced by two equivariant morphisms is equivariant. -/
theorem isModHom_desc {Z : D} [ModObj A Z] (a : X ⟶ Z) (b : Y ⟶ Z) (w : f ≫ a = g ≫ b)
    [IsModHom A a] [IsModHom A b] : letI := h.modObj A; IsModHom A (h.desc a b w) :=
  (h.isModHom_iff A _).mpr ⟨by rwa [h.inl_desc], by rwa [h.inr_desc]⟩

end CategoryTheory.IsPushout

/-! ## Colimits of native right modules

Contributed by Jin-Cheng Guu (jcguu95@gmail.com), aided by Muse Spark, Codex, Claude.
-/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite Limits

namespace CategoryTheory.MonoidalOpposite

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {J : Type u₃} [Category.{v₃} J]

/-- If tensoring on the right with `X` preserves the colimit of `F`, then tensoring on the left
with `mop X` in the monoidal opposite preserves the colimit of `F ⋙ mopFunctor C`: the two
functors agree through `tensorLeftMopIso X`. -/
instance preservesColimit_tensorLeft_mop (X : C) (F : J ⥤ C)
    [PreservesColimit F (tensorRight X)] :
    PreservesColimit (F ⋙ mopFunctor C) (tensorLeft (mop X)) := by
  have : PreservesColimit ((F ⋙ mopFunctor C) ⋙ unmopFunctor C) (tensorRight X) :=
    inferInstanceAs (PreservesColimit F (tensorRight X))
  exact preservesColimit_of_natIso (F ⋙ mopFunctor C) (tensorLeftMopIso X).symm

end CategoryTheory.MonoidalOpposite

namespace CategoryTheory.Mod
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {J : Type u₃} [Category.{v₃} J]

/-- The ambient carrier of native right modules creates colimits of shape `J`
when tensoring on the right by the monoid object preserves these colimits. -/
instance forgetRightCreatesColimitsOfShape (A : C) [MonObj A]
    [PreservesColimitsOfShape J (tensorRight A)] :
    CreatesColimitsOfShape J
      (Mod.forget (D := Cᴹᵒᵖ) (mop A) ⋙ unmopFunctor C) := by
  let : PreservesColimitsOfShape J (tensorLeft (mop A)) :=
    preservesColimitsOfShape_of_natIso (tensorLeftMopIso A).symm
  infer_instance

/-- Native right modules inherit ambient colimits of shape `J` when tensoring
on the right by the monoid object preserves colimits of that shape. -/
instance hasColimitsOfShapeRight (A : C) [MonObj A] [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (tensorRight A)] :
    HasColimitsOfShape J (Mod Cᴹᵒᵖ (mop A)) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (Mod.forget (D := Cᴹᵒᵖ) (mop A) ⋙ unmopFunctor C)

end CategoryTheory.Mod
