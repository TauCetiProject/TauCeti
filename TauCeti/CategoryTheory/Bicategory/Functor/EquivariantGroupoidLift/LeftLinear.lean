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

* for `g : p ⟶ q`, the functor `L.leftLinearTransport g : C p ⥤ C q` is equivariant, in the sense of
  Mathlib's `CategoryTheory.Functor.LeftLinear`;
* the isomorphisms `L.leftLinearTransportId` and `L.leftLinearTransportComp`, which compare
  transport along identities and composites with identities and composites of functors, are
  equivariant;
* for an isomorphism `g : p ≅ q`, `L.leftLinearTransportEquivalence g : C p ≌ C q` is an equivalence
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
@[expose] noncomputable def leftLinearTransport {p q : Γ} (g : p ⟶ q) : C p ⥤ C q :=
  functorOfStrongTrans (L.normalizedTransport.transportStrongTrans g)

/-- **Transport is equivariant** for the actions of `H`. -/
noncomputable instance leftLinearLeftLinearTransport {p q : Γ} (g : p ⟶ q) :
    (L.leftLinearTransport g).LeftLinear (Discrete H) :=
  leftLinearFunctorOfStrongTrans _

/-- The equivariant transport functor is the transport functor of the lift. -/
lemma leftLinearTransport_eq_transport {p q : Γ} (g : p ⟶ q) :
    L.leftLinearTransport g = L.transport g :=
  (rfl)

lemma δₗ_leftLinearTransport {p q : Γ} (g : p ⟶ q) (a : H) (X : C p) :
    δₗ (L.leftLinearTransport g) (Discrete.mk a) X = (L.transportCommIso g a).hom.app X :=
  (rfl)

lemma μₗ_leftLinearTransport {p q : Γ} (g : p ⟶ q) (a : H) (X : C p) :
    μₗ (L.leftLinearTransport g) (Discrete.mk a) X = (L.transportCommIso g a).inv.app X :=
  (rfl)

/-- Transport along an identity is isomorphic to the identity functor of `C p`. -/
noncomputable def leftLinearTransportId (p : Γ) : L.leftLinearTransport (𝟙 p) ≅ 𝟭 (C p) :=
  L.transportId p

/-- The identity isomorphism is that of the lift. -/
lemma leftLinearTransportId_eq_transportId (p : Γ) :
    L.leftLinearTransportId p = L.transportId p :=
  (rfl)

instance isLeftLinear_leftLinearTransportId_hom (p : Γ) :
    NatTrans.IsLeftLinear (L.leftLinearTransportId p).hom (Discrete H) :=
  .of_app_comp_δₗ _ fun a X ↦
    (Category.comp_id _).trans (L.transportCommIso_id p a.as X).symm

/-- The composite of the transports along `g` and `h` is isomorphic to transport along
`g ≫ h = gh`. -/
noncomputable def leftLinearTransportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh := by cat_disch) :
    L.leftLinearTransport g ⋙ L.leftLinearTransport h ≅ L.leftLinearTransport gh :=
  L.transportComp g h gh hgh

/-- The composition isomorphisms are those of the lift. -/
lemma leftLinearTransportComp_eq_transportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) : L.leftLinearTransportComp g h gh hgh = L.transportComp g h gh hgh :=
  (rfl)

instance isLeftLinear_leftLinearTransportComp_hom {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r)
    (gh : p ⟶ r) (hgh : g ≫ h = gh) :
    NatTrans.IsLeftLinear (L.leftLinearTransportComp g h gh hgh).hom (Discrete H) :=
  .of_app_comp_δₗ _ fun a X ↦
    (L.transportCommIso_comp g h gh hgh a.as X).symm.trans (Category.assoc _ _ _).symm

/-- The composition isomorphisms of transport are associative. -/
@[reassoc]
lemma leftLinearTransportComp_associativity {p q r s : Γ} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
    (fg : p ⟶ r) (gh : q ⟶ s) (fgh : p ⟶ s) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (X : C p) :
    (L.leftLinearTransport h).map ((L.leftLinearTransportComp f g fg hfg).hom.app X) ≫
        (L.leftLinearTransportComp fg h fgh hfgh).hom.app X =
      (L.leftLinearTransportComp g h gh hgh).hom.app ((L.leftLinearTransport f).obj X) ≫
        (L.leftLinearTransportComp f gh fgh
          (by rw [← hgh, ← hfgh, ← hfg, Category.assoc])).hom.app X :=
  L.transportComp_associativity f g h fg gh fgh hfg hgh hfgh X

/-- Left unitality of the composition isomorphisms of transport. -/
lemma leftLinearTransportComp_left_unitality {p q : Γ} (g : p ⟶ q) (X : C p) :
    (L.leftLinearTransportComp (𝟙 p) g g).hom.app X =
      (L.leftLinearTransport g).map ((L.leftLinearTransportId p).hom.app X) :=
  L.transportComp_left_unitality g X

/-- Right unitality of the composition isomorphisms of transport. -/
lemma leftLinearTransportComp_right_unitality {p q : Γ} (g : p ⟶ q) (X : C p) :
    (L.leftLinearTransportComp g (𝟙 q) g).hom.app X =
      (L.leftLinearTransportId q).hom.app ((L.leftLinearTransport g).obj X) :=
  L.transportComp_right_unitality g X

/-- **Transport along an isomorphism is an equivariant equivalence** between the categories `C p`
and `C q`. -/
@[expose] noncomputable def leftLinearTransportEquivalence {p q : Γ} (g : p ≅ q) : C p ≌ C q :=
  L.transportEquivalence g

@[simp]
lemma leftLinearTransportEquivalence_functor {p q : Γ} (g : p ≅ q) :
    (L.leftLinearTransportEquivalence g).functor = L.leftLinearTransport g.hom :=
  rfl

@[simp]
lemma leftLinearTransportEquivalence_inverse {p q : Γ} (g : p ≅ q) :
    (L.leftLinearTransportEquivalence g).inverse = L.leftLinearTransport g.inv :=
  rfl

lemma leftLinearTransportEquivalence_unitIso {p q : Γ} (g : p ≅ q) :
    (L.leftLinearTransportEquivalence g).unitIso =
      (L.leftLinearTransportId p).symm ≪≫ (L.leftLinearTransportComp g.hom g.inv (𝟙 p)).symm :=
  L.transportEquivalence_unitIso g

lemma leftLinearTransportEquivalence_counitIso {p q : Γ} (g : p ≅ q) :
    (L.leftLinearTransportEquivalence g).counitIso =
      L.leftLinearTransportComp g.inv g.hom (𝟙 q) ≪≫ L.leftLinearTransportId q :=
  L.transportEquivalence_counitIso g

/-- The unit of transport along an isomorphism is equivariant. -/
instance isLeftLinear_leftLinearTransportEquivalence_unitIso_hom {p q : Γ} (g : p ≅ q) :
    NatTrans.IsLeftLinear (F₂ := L.leftLinearTransport g.hom ⋙ L.leftLinearTransport g.inv)
      (L.leftLinearTransportEquivalence g).unitIso.hom (Discrete H) := by
  rw [leftLinearTransportEquivalence_unitIso]
  exact inferInstanceAs (NatTrans.IsLeftLinear ((L.leftLinearTransportId p).inv ≫
    (L.leftLinearTransportComp g.hom g.inv (𝟙 p)).inv) (Discrete H))

/-- The counit of transport along an isomorphism is equivariant. -/
instance isLeftLinear_leftLinearTransportEquivalence_counitIso_hom {p q : Γ} (g : p ≅ q) :
    NatTrans.IsLeftLinear (F₁ := L.leftLinearTransport g.inv ⋙ L.leftLinearTransport g.hom)
      (L.leftLinearTransportEquivalence g).counitIso.hom (Discrete H) := by
  rw [leftLinearTransportEquivalence_counitIso]
  exact inferInstanceAs (NatTrans.IsLeftLinear ((L.leftLinearTransportComp g.inv g.hom (𝟙 q)).hom ≫
    (L.leftLinearTransportId q).hom) (Discrete H))

section Linear

variable (R : Type*) [Semiring R] [∀ p, Preadditive (C p)] [∀ p, CategoryTheory.Linear R (C p)]

/-- If the lift is scalar-linear, so are its equivariant transport functors. -/
instance linear_leftLinearTransport [IsLinear R L] {p q : Γ} (g : p ⟶ q) :
    (L.leftLinearTransport g).Linear R :=
  IsLinear.linear_transport (L := L) g

/-- The lift is scalar-linear exactly when all its equivariant transport functors are. -/
lemma isLinear_iff_leftLinearTransport :
    IsLinear R L ↔ ∀ (p q : Γ) (g : p ⟶ q), (L.leftLinearTransport g).Linear R :=
  isLinear_iff R L

end Linear

end TauCeti.EquivariantGroupoidLift
