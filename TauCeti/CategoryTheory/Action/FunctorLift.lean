/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Action.Monoidal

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
* `CategoryTheory.Functor.toActionCompForgetIso`: the isomorphism form of `toAction_comp_forget`,
  with the lemmas `toActionCompForgetIso_hom_app` and `toActionCompForgetIso_inv_app`.
* `CategoryTheory.Functor.comp_toAction`: precomposition commutes with `toAction`.
* `CategoryTheory.Functor.toActionMap` and `CategoryTheory.Functor.toActionIso`: a natural
  transformation (respectively isomorphism) that commutes with the actions lifts to the lifted
  functors, with the lemmas `toActionMap_app_hom`, `toActionIso_hom_app_hom` and
  `toActionIso_inv_app_hom`.
* `CategoryTheory.Functor.toAction_additive` and `CategoryTheory.Functor.toAction_linear`:
  the lift of an additive (respectively linear) functor is additive (respectively linear).
* `CategoryTheory.Functor.action_ρ_naturality`: the action of a functor into `Action V G` is
  natural.
* `CategoryTheory.Functor.toAction_comp_forget_self`: lifting the composite of a functor
  `T : D ⥤ Action V G` with `Action.forget` and its actions gives back `T`.
* `CategoryTheory.Functor.actionFunctorEquiv`: functors `D ⥤ Action V G` correspond to pairs of a
  functor `D ⥤ V` and a natural family of actions of `G`, with the lemmas
  `actionFunctorEquiv_apply` and `actionFunctorEquiv_symm_apply`.
* `CategoryTheory.Functor.toActionLaxMonoidal` and `CategoryTheory.Functor.toActionMonoidal`: if
  `F` is lax monoidal (respectively monoidal), its unit map is invariant and its tensor maps commute
  with the actions, then the lift is lax monoidal (respectively monoidal), with the structure maps
  of `F`.
* `CategoryTheory.Functor.asHom_ρ_tensorUnit`: if `F` is monoidal and its unit map is invariant,
  then the monoid acts trivially on the image of the unit.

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

/-- The underlying object of `F.toAction ρ naturality` at `X` is `F.obj X`. -/
@[simp]
theorem toAction_obj_V (X : D) : ((F.toAction ρ naturality).obj X).V = F.obj X :=
  (rfl)

/-- The action of `F.toAction ρ naturality` at `X` is `ρ X`. -/
@[simp]
theorem toAction_obj_ρ (X : D) : ((F.toAction ρ naturality).obj X).ρ = ρ X :=
  (rfl)

/-- The underlying morphism of `F.toAction ρ naturality` at `f` is `F.map f`. -/
@[simp]
theorem toAction_map_hom {X Y : D} (f : X ⟶ Y) :
    ((F.toAction ρ naturality).map f).hom = F.map f :=
  (rfl)

/-- Forgetting the action of `F.toAction ρ naturality` gives back `F`. -/
@[simp]
theorem toAction_comp_forget : F.toAction ρ naturality ⋙ Action.forget V G = F :=
  (rfl)

/-- Forgetting the action of `F.toAction ρ naturality` is isomorphic to `F`. -/
def toActionCompForgetIso : F.toAction ρ naturality ⋙ Action.forget V G ≅ F :=
  Iso.refl _

/-- The components of `toActionCompForgetIso` are identities. -/
@[simp]
theorem toActionCompForgetIso_hom_app (X : D) :
    (F.toActionCompForgetIso ρ naturality).hom.app X = 𝟙 (F.obj X) :=
  (rfl)

/-- The components of the inverse of `toActionCompForgetIso` are identities. -/
@[simp]
theorem toActionCompForgetIso_inv_app (X : D) :
    (F.toActionCompForgetIso ρ naturality).inv.app X = 𝟙 (F.obj X) :=
  (rfl)

/-- Precomposition with a functor `K` commutes with `toAction`. -/
theorem comp_toAction {E : Type*} [Category E] (K : E ⥤ D) :
    K ⋙ F.toAction ρ naturality =
      (K ⋙ F).toAction (fun X => ρ (K.obj X)) (fun g _ _ f => naturality g (K.map f)) :=
  (rfl)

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
@[simp]
theorem toAction_comp_forget_self (T : D ⥤ Action V G) :
    (T ⋙ Action.forget V G).toAction (fun X => (T.obj X).ρ) (action_ρ_naturality T) = T :=
  (rfl)

/-- Functors `D ⥤ Action V G` correspond to functors `F : D ⥤ V` together with actions `ρ X`
of `G` on the objects `F.obj X` such that each `F.map f` commutes with the actions. -/
def actionFunctorEquiv : (D ⥤ Action V G) ≃
    Σ F : D ⥤ V, {ρ : ∀ X, G →* End (F.obj X) //
      ∀ (g : G) {X Y : D} (f : X ⟶ Y), (ρ X g).asHom ≫ F.map f = F.map f ≫ (ρ Y g).asHom} where
  toFun T := ⟨T ⋙ Action.forget V G, fun X => (T.obj X).ρ, action_ρ_naturality T⟩
  invFun p := p.1.toAction p.2.val p.2.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- `actionFunctorEquiv` sends `T` to `T ⋙ Action.forget V G` with the actions of the values
of `T`. -/
@[simp]
theorem actionFunctorEquiv_apply (T : D ⥤ Action V G) :
    actionFunctorEquiv T =
      ⟨T ⋙ Action.forget V G, fun X => (T.obj X).ρ, action_ρ_naturality T⟩ :=
  (rfl)

/-- The inverse of `actionFunctorEquiv` is the lift `toAction`. -/
@[simp]
theorem actionFunctorEquiv_symm_apply :
    actionFunctorEquiv.symm ⟨F, ρ, naturality⟩ = F.toAction ρ naturality :=
  (rfl)

section Maps

variable {F} {ρ} {naturality} (F' : D ⥤ V) (ρ' : ∀ X, G →* End (F'.obj X))
  (naturality' : ∀ (g : G) {X Y : D} (f : X ⟶ Y),
    (ρ' X g).asHom ≫ F'.map f = F'.map f ≫ (ρ' Y g).asHom)

/-- A natural transformation `α : F ⟶ F'` whose components commute with the actions lifts to a
natural transformation between the lifted functors. -/
def toActionMap (α : F ⟶ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.app X = α.app X ≫ (ρ' X g).asHom) :
    F.toAction ρ naturality ⟶ F'.toAction ρ' naturality' where
  app X := ⟨α.app X, fun g => comm g X⟩
  naturality _ _ f := by
    ext
    exact α.naturality f

/-- The underlying morphism of the component of `toActionMap` at `X` is `α.app X`. -/
@[simp]
theorem toActionMap_app_hom (α : F ⟶ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.app X = α.app X ≫ (ρ' X g).asHom) (X : D) :
    ((toActionMap (naturality := naturality) F' ρ' naturality' α comm).app X).hom = α.app X :=
  (rfl)

/-- A natural isomorphism `α : F ≅ F'` whose components commute with the actions lifts to a
natural isomorphism between the lifted functors. -/
def toActionIso (α : F ≅ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.hom.app X = α.hom.app X ≫ (ρ' X g).asHom) :
    F.toAction ρ naturality ≅ F'.toAction ρ' naturality' :=
  NatIso.ofComponents (fun X => Action.mkIso (α.app X) fun g => comm g X) fun f => by
    ext
    exact α.hom.naturality f

/-- The underlying morphism of the component of `toActionIso` at `X` is `α.hom.app X`. -/
@[simp]
theorem toActionIso_hom_app_hom (α : F ≅ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.hom.app X = α.hom.app X ≫ (ρ' X g).asHom)
    (X : D) :
    ((toActionIso (naturality := naturality) F' ρ' naturality' α comm).hom.app X).hom =
      α.hom.app X :=
  (rfl)

/-- The underlying morphism of the inverse component of `toActionIso` at `X` is `α.inv.app X`. -/
@[simp]
theorem toActionIso_inv_app_hom (α : F ≅ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.hom.app X = α.hom.app X ≫ (ρ' X g).asHom)
    (X : D) :
    ((toActionIso (naturality := naturality) F' ρ' naturality' α comm).inv.app X).hom =
      α.inv.app X :=
  (rfl)

end Maps

section Monoidal

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable [MonoidalCategory D] [MonoidalCategory V]

section Lax

variable [F.LaxMonoidal] (hε : ∀ g : G, ε F ≫ (ρ (𝟙_ D) g).asHom = ε F)
  (hμ : ∀ (g : G) (X Y : D),
    ((ρ X g).asHom ⊗ₘ (ρ Y g).asHom) ≫ μ F X Y = μ F X Y ≫ (ρ (X ⊗ Y) g).asHom)

/-- Let `F` be lax monoidal. If the unit map `ε F` is invariant under the action on
`F.obj (𝟙_ D)`, and the tensor maps `μ F X Y` commute with the actions, then
`F.toAction ρ naturality` is lax monoidal, with the unit and tensor maps of `F`. -/
@[instance_reducible]
def toActionLaxMonoidal : (F.toAction ρ naturality).LaxMonoidal where
  ε := ⟨ε F, fun g ↦ (Category.id_comp _).trans (hε g).symm⟩
  μ X Y := ⟨μ F X Y, (hμ · X Y)⟩
  -- `F.toAction ρ naturality` unfolds to `F` on underlying objects and morphisms, so each law on
  -- underlying morphisms is the law of `F`.
  μ_natural_left f Z := Action.Hom.ext (μ_natural_left F f Z)
  μ_natural_right Z f := Action.Hom.ext (μ_natural_right F Z f)
  associativity X Y Z := by
    ext
    simp only [Action.comp_hom, Action.associator_hom_hom]
    exact LaxMonoidal.associativity F X Y Z
  left_unitality X := by
    ext
    simp only [Action.comp_hom, Action.leftUnitor_hom_hom]
    exact LaxMonoidal.left_unitality F X
  right_unitality X := by
    ext
    simp only [Action.comp_hom, Action.rightUnitor_hom_hom]
    exact LaxMonoidal.right_unitality F X

/-- The unit map of `toActionLaxMonoidal` is the unit map of `F`. -/
@[simp]
theorem toActionLaxMonoidal_ε_hom :
    letI := F.toActionLaxMonoidal ρ naturality hε hμ
    (ε (F.toAction ρ naturality)).hom = ε F :=
  (rfl)

/-- The tensor maps of `toActionLaxMonoidal` are the tensor maps of `F`. -/
@[simp]
theorem toActionLaxMonoidal_μ_hom (X Y : D) :
    letI := F.toActionLaxMonoidal ρ naturality hε hμ
    (μ (F.toAction ρ naturality) X Y).hom = μ F X Y :=
  (rfl)

end Lax

variable [F.Monoidal] (hε : ∀ g : G, ε F ≫ (ρ (𝟙_ D) g).asHom = ε F)
  (hμ : ∀ (g : G) (X Y : D),
    ((ρ X g).asHom ⊗ₘ (ρ Y g).asHom) ≫ μ F X Y = μ F X Y ≫ (ρ (X ⊗ Y) g).asHom)

/-- Let `F` be monoidal. If the unit map `ε F` is invariant under the action on `F.obj (𝟙_ D)`,
and the tensor maps `μ F X Y` commute with the actions, then `F.toAction ρ naturality` is monoidal,
with the unit and tensor maps of `F`. -/
@[instance_reducible]
def toActionMonoidal : (F.toAction ρ naturality).Monoidal :=
  let L := F.toActionLaxMonoidal ρ naturality hε hμ
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (εIso F) L.ε.comm
      μIso X Y := Action.mkIso (μIso F X Y) (L.μ X Y).comm
      μIso_hom_natural_left := L.μ_natural_left
      μIso_hom_natural_right := L.μ_natural_right
      associativity := L.associativity
      left_unitality := L.left_unitality
      right_unitality := L.right_unitality }

/-- The unit map of `toActionMonoidal` is the unit map of `F`. -/
@[simp]
theorem toActionMonoidal_ε_hom :
    letI := F.toActionMonoidal ρ naturality hε hμ
    (ε (F.toAction ρ naturality)).hom = ε F :=
  (rfl)

/-- The tensor maps of `toActionMonoidal` are the tensor maps of `F`. -/
@[simp]
theorem toActionMonoidal_μ_hom (X Y : D) :
    letI := F.toActionMonoidal ρ naturality hε hμ
    (μ (F.toAction ρ naturality) X Y).hom = μ F X Y :=
  (rfl)

/-- The inverse unit map of `toActionMonoidal` is the inverse unit map of `F`. -/
@[simp]
theorem toActionMonoidal_η_hom :
    letI := F.toActionMonoidal ρ naturality hε hμ
    (η (F.toAction ρ naturality)).hom = η F :=
  (rfl)

/-- The inverse tensor maps of `toActionMonoidal` are the inverse tensor maps of `F`. -/
@[simp]
theorem toActionMonoidal_δ_hom (X Y : D) :
    letI := F.toActionMonoidal ρ naturality hε hμ
    (δ (F.toAction ρ naturality) X Y).hom = δ F X Y :=
  (rfl)

include hε in
/-- If the unit map `ε F` is invariant under the action on `F.obj (𝟙_ D)`, then the monoid acts
trivially on `F.obj (𝟙_ D)`, because `ε F` is an isomorphism. -/
theorem asHom_ρ_tensorUnit (g : G) : (ρ (𝟙_ D) g).asHom = 𝟙 (F.obj (𝟙_ D)) :=
  (cancel_epi (ε F)).1 ((hε g).trans (Category.comp_id _).symm)

end Monoidal

end CategoryTheory.Functor
