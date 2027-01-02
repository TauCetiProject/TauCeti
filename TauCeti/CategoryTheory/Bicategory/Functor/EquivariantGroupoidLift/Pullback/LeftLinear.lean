/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.LeftLinear
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Basic

/-!
# Equivariant transport in the pullback of an equivariant lift

Let a monoid `H` act on categories `C p`, for `p` in a category `Γ`, let `L` be an equivariant lift
for these actions and `ψ : Λ ⥤ Γ` a functor. The transport functors
`C (ψ l) ⥤ C (ψ l')` of the pullback of `L` along `ψ` are those of `L` along the images of the
arrows of `Λ`. This file shows that this identification is equivariant for `H` and compatible with
identities and composition.

## Main definitions

* `TauCeti.EquivariantGroupoidLift.pullbackActionTransportIso`: the identification of the two
  equivariant transport functors, which is the identity on every object.

## Main results

* `TauCeti.EquivariantGroupoidLift.pullbackActionTransportIso_hom_app_comp_actionTransportId` and
  `TauCeti.EquivariantGroupoidLift.pullbackActionTransportIso_actionTransportComp_hom_app`: it is
  compatible with identities and with composition.
-/

public section

universe w v u₃ v₃ u₂ v₁ u₁

namespace TauCeti.EquivariantGroupoidLift

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H]
  {C : Γ → Type w} [∀ p, Category.{v} (C p)] [∀ p, MonoidalLeftAction (Discrete H) (C p)]
  (L : EquivariantGroupoidLift Γ fun p ↦ pseudofunctor H (C p))
  {Λ : Type u₃} [Category.{v₃} Λ] (ψ : Λ ⥤ Γ) {l l' : Λ} (g : l ⟶ l')

/-- Transport along `g` in the pullback of a lift along `ψ` is transport along `ψ.map g`. -/
noncomputable def pullbackActionTransportIso :
    (L.pullback ψ).actionTransport g ≅ L.actionTransport (ψ.map g) :=
  Iso.refl _

@[simp]
lemma pullbackActionTransportIso_hom_app (X : C (ψ.obj l)) :
    (L.pullbackActionTransportIso ψ g).hom.app X = 𝟙 ((L.actionTransport (ψ.map g)).obj X) :=
  (rfl)

@[simp]
lemma pullbackActionTransportIso_inv_app (X : C (ψ.obj l)) :
    (L.pullbackActionTransportIso ψ g).inv.app X = 𝟙 ((L.actionTransport (ψ.map g)).obj X) :=
  (rfl)

/-- The identification of transport in the pullback is equivariant. -/
instance isLeftLinear_pullbackActionTransportIso_hom :
    NatTrans.IsLeftLinear (L.pullbackActionTransportIso ψ g).hom (Discrete H) :=
  .of_app_comp_δₗ _ fun ⟨a⟩ X ↦ by
    rw [actionTransport_δₗ, actionTransport_δₗ, pullback_transportCommIso]
    -- What is left are composites with identities, see `pullbackActionTransportIso_hom_app`. They
    -- are cancelled by terms, as the transport functors of the two lifts agree only after
    -- unfolding.
    exact ((Category.id_comp _).trans (Category.comp_id _).symm).trans
      (congrArg (_ ≫ ·) (actionHomRight_id _ _).symm)

/-- The identification of transport in the pullback is compatible with identities, after identifying
`ψ.map (𝟙 l)` with `𝟙 (ψ l)`. -/
@[reassoc]
lemma pullbackActionTransportIso_hom_app_comp_actionTransportId (l : Λ) (X : C (ψ.obj l)) :
    (L.pullbackActionTransportIso ψ (𝟙 l)).hom.app X ≫
        eqToHom (by rw [ψ.map_id] : (L.actionTransport (ψ.map (𝟙 l))).obj X =
          (L.actionTransport (𝟙 (ψ.obj l))).obj X) ≫ (L.actionTransportId (ψ.obj l)).hom.app X =
      ((L.pullback ψ).actionTransportId l).hom.app X := by
  rw [pullbackActionTransportIso_hom_app, actionTransportId_eq_transportId,
    actionTransportId_eq_transportId]
  -- The identity is cancelled by a term, as in `isLeftLinear_pullbackActionTransportIso_hom`.
  exact (Category.id_comp _).trans (L.pullback_transportId_hom_app ψ l X).symm

/-- The identification of transport in the pullback is compatible with composition. -/
@[reassoc]
lemma pullbackActionTransportIso_actionTransportComp_hom_app {l l' l'' : Λ} (g : l ⟶ l')
    (h : l' ⟶ l'') (gh : l ⟶ l'') (hgh : g ≫ h = gh) (X : C (ψ.obj l)) :
    ((L.pullback ψ).actionTransportComp g h gh hgh).hom.app X ≫
        (L.pullbackActionTransportIso ψ gh).hom.app X =
      (L.pullbackActionTransportIso ψ h).hom.app (((L.pullback ψ).actionTransport g).obj X) ≫
        (L.actionTransport (ψ.map h)).map ((L.pullbackActionTransportIso ψ g).hom.app X) ≫
          (L.actionTransportComp (ψ.map g) (ψ.map h) (ψ.map gh)
            (by rw [← hgh, ψ.map_comp])).hom.app X := by
  rw [pullbackActionTransportIso_hom_app, pullbackActionTransportIso_hom_app,
    pullbackActionTransportIso_hom_app, actionTransportComp_eq_transportComp,
    actionTransportComp_eq_transportComp, pullback_transportComp]
  -- The identities are cancelled by terms, as in `isLeftLinear_pullbackActionTransportIso_hom`.
  exact (Category.comp_id _).trans ((Category.id_comp _).trans
    ((congrArg (· ≫ _) ((L.actionTransport (ψ.map h)).map_id _)).trans (Category.id_comp _))).symm

end TauCeti.EquivariantGroupoidLift
