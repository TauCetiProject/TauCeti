/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.EquivariantTransport
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Linear
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.StrongTrans

/-!
# Transport of an equivariant lift between categories with a monoid action

Let a monoid `H` act on categories `C p`, for `p` in a category `Γ`, and let `L` be a coherent
equivariant lift (`TauCeti.EquivariantGroupoidLift`) whose prescribed actions are the classifying
pseudofunctors of these actions. The general theory gives transport functors between the values of
the pseudofunctors. This file states the result in terms of the categories `C p` and their actions:

* for `g : p ⟶ q`, the functor `L.actionTransport g : C p ⥤ C q` is equivariant, in the sense of
  Mathlib's `CategoryTheory.Functor.LeftLinear`;
* the isomorphisms `L.actionTransportId` and `L.actionTransportComp`, which compare
  transport along identities and composites with identities and composites of functors, are
  equivariant;
* for an isomorphism `g : p ≅ q`, `L.actionTransportEquivalence g : C p ≌ C q` is an equivalence
  with equivariant functor, inverse, unit and counit;
* if the lift is scalar-linear, so are the functors.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §1.3: families of categories with an action of a group.
-/

public section

universe w v u₂ v₁ u₁

namespace TauCeti.EquivariantGroupoidLift

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H]
  {C : Γ → Type w} [∀ p, Category.{v} (C p)] [∀ p, MonoidalLeftAction (Discrete H) (C p)]
  (L : EquivariantGroupoidLift Γ fun p ↦ pseudofunctor H (C p))

/-- Transport along `g : p ⟶ q`, as a functor between the categories `C p` and `C q` on which `H`
acts. -/
-- Exposed so that its lineators are definitionally the isomorphisms `L.transportCommIso g a`, whose
-- types mention the values of the classifying pseudofunctors instead of `C p` and `C q`.
@[expose] noncomputable def actionTransport {p q : Γ} (g : p ⟶ q) : C p ⥤ C q :=
  functorOfStrongTrans (L.normalizedTransport.transportStrongTrans g)

/-- **Transport is equivariant** for the actions of `H`. -/
noncomputable instance leftLinearActionTransport {p q : Γ} (g : p ⟶ q) :
    (L.actionTransport g).LeftLinear (Discrete H) :=
  leftLinearFunctorOfStrongTrans _

/-- The equivariant transport functor is the transport functor of the lift. -/
lemma actionTransport_eq_transport {p q : Γ} (g : p ⟶ q) :
    L.actionTransport g = L.transport g :=
  (rfl)

@[simp]
lemma actionTransport_δₗ {p q : Γ} (g : p ⟶ q) (a : H) (X : C p) :
    δₗ (L.actionTransport g) (Discrete.mk a) X = (L.transportCommIso g a).hom.app X :=
  (rfl)

@[simp]
lemma actionTransport_μₗ {p q : Γ} (g : p ⟶ q) (a : H) (X : C p) :
    μₗ (L.actionTransport g) (Discrete.mk a) X = (L.transportCommIso g a).inv.app X :=
  (rfl)

/-- Transport along an identity is isomorphic to the identity functor of `C p`. -/
noncomputable def actionTransportId (p : Γ) : L.actionTransport (𝟙 p) ≅ 𝟭 (C p) :=
  L.transportId p

/-- The identity isomorphism is that of the lift. -/
lemma actionTransportId_eq_transportId (p : Γ) :
    L.actionTransportId p = L.transportId p :=
  (rfl)

instance isLeftLinear_actionTransportId_hom (p : Γ) :
    NatTrans.IsLeftLinear (L.actionTransportId p).hom (Discrete H) :=
  -- The lineators of transport are by definition the components of `L.transportCommIso`, see
  -- `actionTransport_δₗ`, and those of the identity functor are identities.
  .of_app_comp_δₗ _ fun a X ↦
    (Category.comp_id _).trans (L.transportCommIso_id p a.as X).symm

/-- The composite of the transports along `g` and `h` is isomorphic to transport along
`g ≫ h = gh`. -/
noncomputable def actionTransportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh := by cat_disch) :
    L.actionTransport g ⋙ L.actionTransport h ≅ L.actionTransport gh :=
  L.transportComp g h gh hgh

/-- The composition isomorphisms are those of the lift. -/
lemma actionTransportComp_eq_transportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) : L.actionTransportComp g h gh hgh = L.transportComp g h gh hgh :=
  (rfl)

instance isLeftLinear_actionTransportComp_hom {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r)
    (gh : p ⟶ r) (hgh : g ≫ h = gh) :
    NatTrans.IsLeftLinear (L.actionTransportComp g h gh hgh).hom (Discrete H) :=
  -- The lineators of transport are by definition the components of `L.transportCommIso`, see
  -- `actionTransport_δₗ`, and those of a composite functor are composites.
  .of_app_comp_δₗ _ fun a X ↦
    (L.transportCommIso_comp g h gh hgh a.as X).symm.trans (Category.assoc _ _ _).symm

/-- **Transport along an isomorphism is an equivariant equivalence** between the categories `C p`
and `C q`. -/
@[expose] noncomputable def actionTransportEquivalence {p q : Γ} (g : p ≅ q) : C p ≌ C q :=
  L.transportEquivalence g

@[simp]
lemma actionTransportEquivalence_functor {p q : Γ} (g : p ≅ q) :
    (L.actionTransportEquivalence g).functor = L.actionTransport g.hom :=
  rfl

@[simp]
lemma actionTransportEquivalence_inverse {p q : Γ} (g : p ≅ q) :
    (L.actionTransportEquivalence g).inverse = L.actionTransport g.inv :=
  rfl

/-- The equivalence of transport along an isomorphism is that of the lift. -/
-- Proved by `rfl`, not `(rfl)`, so that `dsimp` can rewrite with it: the types of the unit and
-- counit depend on the equivalence, which `rw` does not allow.
lemma actionTransportEquivalence_eq_transportEquivalence {p q : Γ} (g : p ≅ q) :
    L.actionTransportEquivalence g = L.transportEquivalence g :=
  rfl

/-- The unit of transport along an isomorphism is equivariant. -/
instance isLeftLinear_actionTransportEquivalence_unitIso_hom {p q : Γ} (g : p ≅ q) :
    NatTrans.IsLeftLinear (F₂ := L.actionTransport g.hom ⋙ L.actionTransport g.inv)
      (L.actionTransportEquivalence g).unitIso.hom (Discrete H) := by
  have h : (L.actionTransportEquivalence g).unitIso =
      (L.actionTransportId p).symm ≪≫ (L.actionTransportComp g.hom g.inv (𝟙 p)).symm := by
    rw [actionTransportId_eq_transportId, actionTransportComp_eq_transportComp]
    dsimp only [actionTransportEquivalence_eq_transportEquivalence]
    exact L.transportEquivalence_unitIso g
  rw [h, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom]
  infer_instance

/-- The counit of transport along an isomorphism is equivariant. -/
instance isLeftLinear_actionTransportEquivalence_counitIso_hom {p q : Γ} (g : p ≅ q) :
    NatTrans.IsLeftLinear (F₁ := L.actionTransport g.inv ⋙ L.actionTransport g.hom)
      (L.actionTransportEquivalence g).counitIso.hom (Discrete H) := by
  have h : (L.actionTransportEquivalence g).counitIso =
      L.actionTransportComp g.inv g.hom (𝟙 q) ≪≫ L.actionTransportId q := by
    rw [actionTransportId_eq_transportId, actionTransportComp_eq_transportComp]
    dsimp only [actionTransportEquivalence_eq_transportEquivalence]
    exact L.transportEquivalence_counitIso g
  rw [h, Iso.trans_hom]
  infer_instance

section Linear

variable (R : Type*) [Semiring R] [∀ p, Preadditive (C p)] [∀ p, CategoryTheory.Linear R (C p)]

/-- If the lift is scalar-linear, so are its equivariant transport functors. -/
instance linear_actionTransport [IsLinear R L] {p q : Γ} (g : p ⟶ q) :
    (L.actionTransport g).Linear R := by
  rw [actionTransport_eq_transport]
  exact IsLinear.linear_transport g

end Linear

end TauCeti.EquivariantGroupoidLift
