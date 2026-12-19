/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits

/-!
# Lifting a functor with natural monoid actions to a functor into actions

Let `F : D ⥤ V` be a functor and let `G` be a monoid. Suppose that each object `F.obj X` carries
an action `ρ X : G →* End (F.obj X)` and that the morphisms `F.map f` commute with these actions.
Then `F` lifts to a functor `D ⥤ Action V G`. Conversely, every functor `D ⥤ Action V G` arises
in this way from its composite with the forgetful functor. This is used to describe a functor
whose values carry a compatible action of a monoid as a functor into the category of actions.

## Main results

* `CategoryTheory.Functor.toAction`: the lift of `F` to a functor `D ⥤ Action V G`.
* `CategoryTheory.Functor.toAction_obj_V`, `CategoryTheory.Functor.toAction_obj_ρ` and
  `CategoryTheory.Functor.toAction_map_hom`: the values of `toAction` on objects and morphisms.
* `CategoryTheory.Functor.toAction_comp_forget`: composing `toAction` with `Action.forget`
  gives back `F`.
* `CategoryTheory.Functor.toAction_additive` and `CategoryTheory.Functor.toAction_linear`:
  the lift of an additive (respectively linear) functor is additive (respectively linear).
* `CategoryTheory.Functor.action_ρ_naturality`: the action of a functor into `Action V G` is
  natural.
* `CategoryTheory.Functor.toAction_comp_forget_self`: lifting the composite of a functor
  `T : D ⥤ Action V G` with `Action.forget` and its actions gives back `T`.
* `CategoryTheory.Functor.toActionEquiv`: functors `D ⥤ Action V G` correspond to pairs of a
  functor `D ⥤ V` and a natural family of actions of `G`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {D : Type*} [Category D] {V : Type*} [Category V] {G : Type*} [Monoid G]
  (F : D ⥤ V) (ρ : ∀ X, G →* End (F.obj X))
  (naturality : ∀ (g : G) {X Y : D} (f : X ⟶ Y),
    (ρ X g).asHom ≫ F.map f = F.map f ≫ (ρ Y g).asHom)

/-- A functor `F : D ⥤ V` with an action `ρ X` of a monoid `G` on each `F.obj X`, such that
each `F.map f` commutes with the actions, lifts to a functor `D ⥤ Action V G`. -/
-- The objects must unfold, so that the lemmas below have the types `F.obj X`.
@[expose] def toAction : D ⥤ Action V G where
  obj X := ⟨F.obj X, ρ X⟩
  map f := ⟨F.map f, fun g => naturality g f⟩
  map_id X := by ext; simp
  map_comp f g := by ext; simp

@[simp]
theorem toAction_obj_V (X : D) : ((F.toAction ρ naturality).obj X).V = F.obj X :=
  (rfl)

@[simp]
theorem toAction_obj_ρ (X : D) : ((F.toAction ρ naturality).obj X).ρ = ρ X :=
  (rfl)

@[simp]
theorem toAction_map_hom {X Y : D} (f : X ⟶ Y) :
    ((F.toAction ρ naturality).map f).hom = F.map f :=
  (rfl)

/-- Forgetting the action of `F.toAction ρ naturality` gives back `F`. -/
theorem toAction_comp_forget : F.toAction ρ naturality ⋙ Action.forget V G = F :=
  rfl

/-- The lift of an additive functor to `Action V G` is additive. -/
instance toAction_additive [Preadditive D] [Preadditive V] [F.Additive] :
    (F.toAction ρ naturality).Additive where
  map_add := by
    intros
    ext
    exact F.map_add

/-- The lift of an `R`-linear functor to `Action V G` is `R`-linear. -/
instance toAction_linear {R : Type*} [Semiring R] [Preadditive D] [Preadditive V]
    [CategoryTheory.Linear R D] [CategoryTheory.Linear R V] [F.Linear R] :
    (F.toAction ρ naturality).Linear R where
  map_smul _ _ := by
    ext
    exact F.map_smul _ _

/-- The actions of a functor `T : D ⥤ Action V G` on the values of `T ⋙ Action.forget V G`
commute with the images of morphisms. -/
theorem action_ρ_naturality (T : D ⥤ Action V G) (g : G) {X Y : D} (f : X ⟶ Y) :
    ((T.obj X).ρ g).asHom ≫ (T ⋙ Action.forget V G).map f =
      (T ⋙ Action.forget V G).map f ≫ ((T.obj Y).ρ g).asHom :=
  (T.map f).comm g

/-- Lifting `T ⋙ Action.forget V G` with the actions of the values of `T` gives back `T`. -/
theorem toAction_comp_forget_self (T : D ⥤ Action V G) :
    (T ⋙ Action.forget V G).toAction (fun X => (T.obj X).ρ) (action_ρ_naturality T) = T :=
  rfl

/-- Functors `D ⥤ Action V G` correspond to functors `F : D ⥤ V` together with actions `ρ X`
of `G` on the objects `F.obj X` such that each `F.map f` commutes with the actions. -/
def toActionEquiv : (D ⥤ Action V G) ≃
    Σ F : D ⥤ V, {ρ : ∀ X, G →* End (F.obj X) //
      ∀ (g : G) {X Y : D} (f : X ⟶ Y), (ρ X g).asHom ≫ F.map f = F.map f ≫ (ρ Y g).asHom} where
  toFun T := ⟨T ⋙ Action.forget V G, fun X => (T.obj X).ρ, action_ρ_naturality T⟩
  invFun p := p.1.toAction p.2.val p.2.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- `toActionEquiv` sends `T` to `T ⋙ Action.forget V G` with the actions of the values of `T`. -/
@[simp]
theorem toActionEquiv_apply (T : D ⥤ Action V G) :
    toActionEquiv T = ⟨T ⋙ Action.forget V G, fun X => (T.obj X).ρ, action_ρ_naturality T⟩ :=
  (rfl)

/-- The inverse of `toActionEquiv` is the lift `toAction`. -/
@[simp]
theorem toActionEquiv_symm_apply :
    toActionEquiv.symm ⟨F, ρ, naturality⟩ = F.toAction ρ naturality :=
  (rfl)

end CategoryTheory.Functor
