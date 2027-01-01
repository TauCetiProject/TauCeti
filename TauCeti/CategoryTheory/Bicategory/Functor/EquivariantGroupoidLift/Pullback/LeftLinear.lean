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
arrows of `Λ`. This file shows that this identification is equivariant for `H`.

## Main definitions

* `TauCeti.EquivariantGroupoidLift.pullbackActionTransportIso`: the identification of the two
  equivariant transport functors, which is the identity on every object.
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

end TauCeti.EquivariantGroupoidLift
