/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Equivariance
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.EquivariantTransport
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Hom.TransportEquivariance
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Linear
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Transport.Basic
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
* given isomorphisms of transport along two composable arrows with functors `F` and `G`, transport
  along the composite is isomorphic to `F ⋙ G` (`actionTransportIsoComp`), and given one with the
  functor of an equivalence `T`, transport along the inverse arrow is isomorphic to the inverse of
  `T` (`actionTransportIsoInv`), equivariantly if the given isomorphisms are equivariant;
* if the lift is scalar-linear, so are the functors;
* a morphism of lifts gives equivariant isomorphisms `Hom.actionTransportIso` between their
  transport functors, compatible with identities and composition.

Conversely, `NormalizedTransport.ofLeftLinear` builds normalized transport data, hence a lift, from
equivariant functors `E g : C p ⥤ C q` with associative and unital equivariant isomorphisms
`E (𝟙 p) ≅ 𝟭` and `E g ⋙ E h ≅ E (g ≫ h)`. Transport in this lift is isomorphic to `E g` by
`NormalizedTransport.toLiftTransportIso`, and the isomorphism is equivariant.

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

omit [Category.{v₁} Γ] in
/-- The composition comparisons of the action classified by `pseudofunctor H (C p)` are the
associators. -/
@[simp]
lemma actComp_pseudofunctor_hom_app (p : Γ) (a b : SingleObj.star H ⟶ SingleObj.star H) (X : C p) :
    (actComp (fun p ↦ pseudofunctor H (C p)) p a b (a ≫ b) rfl).hom.app X =
      (αₗ (Discrete.mk b : Discrete H) (Discrete.mk a) X).hom :=
  (actComp_hom_app_eq_mapComp (actions := fun p ↦ pseudofunctor H (C p)) p
    (.toLoc a) (.toLoc b) X).trans
      (pseudofunctor_mapComp_hom_toNatTrans_app (.toLoc a) (.toLoc b) X)

omit [Category.{v₁} Γ] in
/-- The unit comparisons of the action classified by `pseudofunctor H (C p)` are the unitors. -/
@[simp]
lemma actId_pseudofunctor_hom_app (p : Γ) (X : C p) :
    (actId (fun p ↦ pseudofunctor H (C p)) p).hom.app X = (λₗ[Discrete H] X).hom :=
  ((actId_hom_app (actions := fun p ↦ pseudofunctor H (C p)) p X).trans
    (congrArg (fun e : (pseudofunctor H (C p)).map (𝟙 _) ≅ 𝟙 _ ↦ e.hom.toNatTrans.app X)
      (Pseudofunctor.mapId'_eq_mapId _ _))).trans
    (pseudofunctor_mapId_hom_toNatTrans_app ⟨SingleObj.star H⟩ X)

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

/-- The unit of transport along an isomorphism is the inverse of the isomorphism of transport along
`g.hom ≫ g.inv = 𝟙 p` with the identity. -/
lemma actionTransportEquivalence_unitIso {p q : Γ} (g : p ≅ q) :
    (L.actionTransportEquivalence g).unitIso =
      (L.actionTransportId p).symm ≪≫ (L.actionTransportComp g.hom g.inv (𝟙 p)).symm := by
  rw [actionTransportId_eq_transportId, actionTransportComp_eq_transportComp]
  dsimp only [actionTransportEquivalence_eq_transportEquivalence]
  exact L.transportEquivalence_unitIso g

/-- The unit of transport along an isomorphism is equivariant. -/
instance isLeftLinear_actionTransportEquivalence_unitIso_hom {p q : Γ} (g : p ≅ q) :
    NatTrans.IsLeftLinear (F₂ := L.actionTransport g.hom ⋙ L.actionTransport g.inv)
      (L.actionTransportEquivalence g).unitIso.hom (Discrete H) := by
  rw [actionTransportEquivalence_unitIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom]
  infer_instance

/-- The counit of transport along an isomorphism is the isomorphism of transport along
`g.inv ≫ g.hom = 𝟙 q` with the identity. -/
lemma actionTransportEquivalence_counitIso {p q : Γ} (g : p ≅ q) :
    (L.actionTransportEquivalence g).counitIso =
      L.actionTransportComp g.inv g.hom (𝟙 q) ≪≫ L.actionTransportId q := by
  rw [actionTransportId_eq_transportId, actionTransportComp_eq_transportComp]
  dsimp only [actionTransportEquivalence_eq_transportEquivalence]
  exact L.transportEquivalence_counitIso g

/-- The counit of transport along an isomorphism is equivariant. -/
instance isLeftLinear_actionTransportEquivalence_counitIso_hom {p q : Γ} (g : p ≅ q) :
    NatTrans.IsLeftLinear (F₁ := L.actionTransport g.inv ⋙ L.actionTransport g.hom)
      (L.actionTransportEquivalence g).counitIso.hom (Discrete H) := by
  rw [actionTransportEquivalence_counitIso, Iso.trans_hom]
  infer_instance

/-! ### Transport along composites and inverses of arrows with known transport -/

section KnownTransport

variable {L}

/-- If transport along `g : p ⟶ q` is isomorphic to `F` and transport along `h : q ⟶ r` to `G`, then
transport along `g ≫ h = gh` is isomorphic to `F ⋙ G`. -/
noncomputable def actionTransportIsoComp {p q r : Γ} {g : p ⟶ q} {h : q ⟶ r} {F : C p ⥤ C q}
    {G : C q ⥤ C r} (i : L.actionTransport g ≅ F) (j : L.actionTransport h ≅ G) (gh : p ⟶ r)
    (hgh : g ≫ h = gh := by cat_disch) : L.actionTransport gh ≅ F ⋙ G :=
  (L.actionTransportComp g h gh hgh).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫
    Functor.isoWhiskerLeft F j

@[reassoc (attr := simp)]
lemma actionTransportComp_hom_app_comp_actionTransportIsoComp_hom_app {p q r : Γ} {g : p ⟶ q}
    {h : q ⟶ r} {F : C p ⥤ C q} {G : C q ⥤ C r} (i : L.actionTransport g ≅ F)
    (j : L.actionTransport h ≅ G) (gh : p ⟶ r) (hgh : g ≫ h = gh) (X : C p) :
    (L.actionTransportComp g h gh hgh).hom.app X ≫ (actionTransportIsoComp i j gh hgh).hom.app X =
      (L.actionTransport h).map (i.hom.app X) ≫ j.hom.app (F.obj X) := by
  simp [actionTransportIsoComp]

/-- The isomorphism for a composite is equivariant if those for the two arrows are. -/
instance isLeftLinear_actionTransportIsoComp_hom {p q r : Γ} {g : p ⟶ q} {h : q ⟶ r}
    {F : C p ⥤ C q} {G : C q ⥤ C r} [F.LaxLeftLinear (Discrete H)] [G.LaxLeftLinear (Discrete H)]
    (i : L.actionTransport g ≅ F) (j : L.actionTransport h ≅ G) (gh : p ⟶ r) (hgh : g ≫ h = gh)
    [NatTrans.IsLeftLinear i.hom (Discrete H)] [NatTrans.IsLeftLinear j.hom (Discrete H)] :
    NatTrans.IsLeftLinear (actionTransportIsoComp i j gh hgh).hom (Discrete H) := by
  rw [actionTransportIsoComp, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- If transport along an isomorphism `g` is isomorphic to the functor of an equivalence `T`, then
transport along the inverse of `g` is isomorphic to the inverse of `T`. -/
noncomputable def actionTransportIsoInv {p q : Γ} {g : p ⟶ q} [IsIso g] {T : C p ≌ C q}
    (i : L.actionTransport g ≅ T.functor) : L.actionTransport (inv g) ≅ T.inverse :=
  -- The functor and the inverse of `actionTransportEquivalence` are by definition the transports
  -- along `g` and `inv g`.
  conjugateIsoEquiv (L.actionTransportEquivalence (asIso g)).toAdjunction
    T.toAdjunction i.symm

/-- The isomorphism for the inverse arrow is the conjugate of the inverse of the given one. -/
-- This holds by definition. The functors of `actionTransportEquivalence (asIso g)` are, also by
-- definition, the transports along `g` and `inv g`.
private lemma actionTransportIsoInv_hom {p q : Γ} {g : p ⟶ q} [IsIso g] {T : C p ≌ C q}
    (i : L.actionTransport g ≅ T.functor) : (actionTransportIsoInv i).hom =
      conjugateEquiv (L.actionTransportEquivalence (asIso g)).toAdjunction T.toAdjunction i.inv :=
  rfl

/-- The isomorphism for the inverse arrow is the one compatible with the counits: the isomorphisms
for the inverse of `g` and for `g`, followed by the counit of `T`, compose to the isomorphism of
transport along `inv g ≫ g = 𝟙 q` with the identity. -/
@[reassoc]
lemma map_actionTransportIsoInv_hom_app_comp_hom_app_comp_counit {p q : Γ} {g : p ⟶ q} [IsIso g]
    {T : C p ≌ C q} (i : L.actionTransport g ≅ T.functor) (Y : C q) :
    (L.actionTransport g).map ((actionTransportIsoInv i).hom.app Y) ≫
        i.hom.app (T.inverse.obj Y) ≫ T.counitIso.hom.app Y =
      (L.actionTransportComp (inv g) g (𝟙 q) (IsIso.inv_hom_id g)).hom.app Y ≫
        (L.actionTransportId q).hom.app Y := by
  let G := L.actionTransportEquivalence (asIso g)
  have key (i' : G.functor ≅ T.functor) :
      G.functor.map ((conjugateEquiv G.toAdjunction T.toAdjunction i'.inv).app Y) ≫
        i'.hom.app (T.inverse.obj Y) ≫ T.counitIso.hom.app Y = G.counitIso.hom.app Y := by
    simp
  rw [L.actionTransportEquivalence_counitIso (asIso g), Iso.trans_hom, NatTrans.comp_app] at key
  rw [actionTransportIsoInv_hom]
  -- The functor of `G` is by definition transport along `g`, see
  -- `actionTransportEquivalence_functor`.
  exact key i

/-- The isomorphism for the inverse arrow is equivariant if the one for the arrow is, for the
equivariant structure `CategoryTheory.Equivalence.inverseLeftLinear` on the inverse. -/
theorem isLeftLinear_actionTransportIsoInv_hom {p q : Γ} {g : p ⟶ q} [IsIso g] {T : C p ≌ C q}
    [T.functor.LeftLinear (Discrete H)] (i : L.actionTransport g ≅ T.functor)
    [hi : NatTrans.IsLeftLinear i.hom (Discrete H)] :
    letI := T.inverseLeftLinear (Discrete H)
    NatTrans.IsLeftLinear (actionTransportIsoInv i).hom (Discrete H) := by
  let := T.inverseLeftLinear (Discrete H)
  let G := L.actionTransportEquivalence (asIso g)
  -- The functor and the inverse of `G` are by definition the transports along `g` and `inv g`.
  let : G.functor.LeftLinear (Discrete H) := L.leftLinearActionTransport g
  let : G.inverse.LeftLinear (Discrete H) := L.leftLinearActionTransport (inv g)
  have : NatTrans.IsLeftLinear G.toAdjunction.counit (Discrete H) :=
    L.isLeftLinear_actionTransportEquivalence_counitIso_hom (asIso g)
  have : NatTrans.IsLeftLinear T.toAdjunction.unit (Discrete H) := T.isLeftLinear_unit (Discrete H)
  have : NatTrans.IsLeftLinear (F₂ := G.functor) i.inv (Discrete H) :=
    inferInstanceAs (NatTrans.IsLeftLinear (F₂ := L.actionTransport g) i.inv (Discrete H))
  rw [actionTransportIsoInv_hom]
  exact Adjunction.isLeftLinear_conjugateEquiv G.toAdjunction T.toAdjunction i.inv

end KnownTransport

namespace Hom

variable {L} {L' : EquivariantGroupoidLift Γ fun p ↦ pseudofunctor H (C p)} (φ : L.Hom L')

/-- A morphism of lifts identifies their equivariant transport functors. -/
noncomputable def actionTransportIso {p q : Γ} (g : p ⟶ q) :
    L.actionTransport g ≅ L'.actionTransport g :=
  φ.transportIso g

/-- The identification of the equivariant transport functors is that of the transport functors of
the lifts. -/
lemma actionTransportIso_eq_transportIso {p q : Γ} (g : p ⟶ q) :
    φ.actionTransportIso g = φ.transportIso g :=
  (rfl)

instance isLeftLinear_actionTransportIso_hom {p q : Γ} (g : p ⟶ q) :
    NatTrans.IsLeftLinear (φ.actionTransportIso g).hom (Discrete H) :=
  -- The lineators of transport are by definition the components of `L.transportCommIso`, see
  -- `actionTransport_δₗ`.
  .of_app_comp_δₗ _ fun a X ↦ (φ.transportIso_transportCommIso g a.as X).symm

/-- The identification of the equivariant transport functors is compatible with identities. -/
@[reassoc]
lemma actionTransportIso_hom_app_comp_actionTransportId (p : Γ) (X : C p) :
    (φ.actionTransportIso (𝟙 p)).hom.app X ≫ (L'.actionTransportId p).hom.app X =
      (L.actionTransportId p).hom.app X :=
  -- `actionTransport` and its isomorphisms are those of the lift, by definition, see
  -- `actionTransport_eq_transport`.
  φ.transportIso_hom_app_comp_transportId p X

/-- The identification of the equivariant transport functors is compatible with composition. -/
@[reassoc]
lemma actionTransportIso_actionTransportComp_hom_app {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r)
    (gh : p ⟶ r) (hgh : g ≫ h = gh) (X : C p) :
    (L.actionTransportComp g h gh hgh).hom.app X ≫ (φ.actionTransportIso gh).hom.app X =
      (φ.actionTransportIso h).hom.app ((L.actionTransport g).obj X) ≫
        (L'.actionTransport h).map ((φ.actionTransportIso g).hom.app X) ≫
          (L'.actionTransportComp g h gh hgh).hom.app X :=
  -- As for `actionTransportIso_hom_app_comp_actionTransportId`.
  φ.transportIso_transportComp_hom_app g h gh hgh X

end Hom

namespace NormalizedTransport

variable
  (E : ∀ {p q : Γ}, (p ⟶ q) → (C p ⥤ C q))
  [∀ {p q : Γ} (g : p ⟶ q), (E g).LeftLinear (Discrete H)]
  (η : ∀ p, E (𝟙 p) ≅ 𝟭 (C p))
  (μ : ∀ {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r), g ≫ h = gh → (E g ⋙ E h ≅ E gh))
  [∀ p, NatTrans.IsLeftLinear (η p).hom (Discrete H)]
  [∀ {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r) (hgh : g ≫ h = gh),
    NatTrans.IsLeftLinear (μ g h gh hgh).hom (Discrete H)]
  (assoc : ∀ {p q r s : Γ} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) (fg : p ⟶ r) (gh : q ⟶ s)
    (fgh : p ⟶ s) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (X : C p),
    (E h).map ((μ f g fg hfg).hom.app X) ≫ (μ fg h fgh hfgh).hom.app X =
      (μ g h gh hgh).hom.app ((E f).obj X) ≫
        (μ f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app X)
  (left_unit : ∀ {p q : Γ} (g : p ⟶ q) (X : C p),
    (μ (𝟙 p) g g (Category.id_comp g)).hom.app X = (E g).map ((η p).hom.app X))
  (right_unit : ∀ {p q : Γ} (g : p ⟶ q) (X : C p),
    (μ g (𝟙 q) g (Category.comp_id g)).hom.app X = (η q).hom.app ((E g).obj X))

/-- **Normalized transport data from equivariant functors.** Equivariant functors `E g : C p ⥤ C q`
for the arrows `g : p ⟶ q` of `Γ`, with equivariant isomorphisms `E (𝟙 p) ≅ 𝟭` and
`E g ⋙ E h ≅ E gh` which are associative and unital, are normalized transport data for the actions
of `H`. The isomorphisms commuting transport with the actions are given by the lineators. -/
-- Exposed so that its data are definitionally the given ones, as needed to state the lemmas below.
@[expose] noncomputable def ofLeftLinear :
    NormalizedTransport Γ fun p ↦ pseudofunctor H (C p) where
  transport g := E g
  transportId p := η p
  transportComp g h gh hgh := μ g h gh hgh
  transportCommIso g a := (E g).commActionLeftIso (Discrete.mk a)
  transportComp_associativity := assoc
  transportComp_left_unitality := left_unit
  transportComp_right_unitality := right_unit
  -- The values of the classifying pseudofunctors are `C p` and `actionLeft` only by definition, so
  -- rewriting in the goals does not apply. Each condition is first stated for objects of `C p`,
  -- where it is a coherence of the lineators.
  transportCommIso_comp {p q r} g h gh hgh a X := by
    have key (Y : C p) : (E h).map (((E g).commActionLeftIso (Discrete.mk a)).hom.app Y) ≫
          ((E h).commActionLeftIso (Discrete.mk a)).hom.app ((E g).obj Y) ≫
            (Discrete.mk a : Discrete H) ⊴ₗ (μ g h gh hgh).hom.app Y =
        (μ g h gh hgh).hom.app ((Discrete.mk a : Discrete H) ⊙ₗ Y) ≫
          ((E gh).commActionLeftIso (Discrete.mk a)).hom.app Y := by
      rw [Functor.commActionLeftIso_hom_app, Functor.commActionLeftIso_hom_app,
        Functor.commActionLeftIso_hom_app]
      -- This is the equivariance of `μ g h gh hgh`: the lineators of `E g ⋙ E h` are the composites
      -- on the left, by definition.
      exact (Category.assoc _ _ _).symm.trans
        (NatTrans.IsLeftLinear.app_comp_δₗ (μ g h gh hgh).hom (Discrete.mk a : Discrete H) Y).symm
    exact key X
  transportCommIso_actComp {p q} g a b ab hab X := by
    subst hab
    have key (Y : C p) :
        (E g).map ((actComp (fun p ↦ pseudofunctor H (C p)) p a b _ rfl).hom.app Y) ≫
          ((E g).commActionLeftIso (Discrete.mk b)).hom.app ((Discrete.mk a : Discrete H) ⊙ₗ Y) ≫
            (Discrete.mk b : Discrete H) ⊴ₗ ((E g).commActionLeftIso (Discrete.mk a)).hom.app Y =
        ((E g).commActionLeftIso (Discrete.mk b ⊗ Discrete.mk a)).hom.app Y ≫
          (actComp (fun p ↦ pseudofunctor H (C p)) q a b _ rfl).hom.app ((E g).obj Y) := by
      rw [actComp_pseudofunctor_hom_app, actComp_pseudofunctor_hom_app,
        Functor.commActionLeftIso_hom_app, Functor.commActionLeftIso_hom_app,
        Functor.commActionLeftIso_hom_app]
      exact (δₗ_associativity (E g) _ _ Y).symm
    exact key X
  transportCommIso_id p a X := by
    have key (Y : C p) : ((E (𝟙 p)).commActionLeftIso (Discrete.mk a)).hom.app Y ≫
          (Discrete.mk a : Discrete H) ⊴ₗ (η p).hom.app Y =
        (η p).hom.app ((Discrete.mk a : Discrete H) ⊙ₗ Y) := by
      rw [Functor.commActionLeftIso_hom_app]
      -- This is the equivariance of `η p`: the lineators of the identity functor are identities, by
      -- definition.
      exact (NatTrans.IsLeftLinear.app_comp_δₗ (η p).hom _ Y).symm.trans (Category.comp_id _)
    exact key X
  transportCommIso_actId {p q} g X := by
    have key (Y : C p) : ((E g).commActionLeftIso (𝟙_ (Discrete H))).hom.app Y ≫
          (actId (fun p ↦ pseudofunctor H (C p)) q).hom.app ((E g).obj Y) =
        (E g).map ((actId (fun p ↦ pseudofunctor H (C p)) p).hom.app Y) := by
      rw [actId_pseudofunctor_hom_app, actId_pseudofunctor_hom_app,
        Functor.commActionLeftIso_hom_app]
      exact δₗ_unitality_hom (E g) Y
    exact key X

@[simp]
lemma ofLeftLinear_transport {p q : Γ} (g : p ⟶ q) :
    (ofLeftLinear (H := H) E η μ assoc left_unit right_unit).transport g = E g :=
  rfl

@[simp]
lemma ofLeftLinear_transportId (p : Γ) :
    (ofLeftLinear (H := H) E η μ assoc left_unit right_unit).transportId p = η p :=
  rfl

@[simp]
lemma ofLeftLinear_transportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) :
    (ofLeftLinear (H := H) E η μ assoc left_unit right_unit).transportComp g h gh hgh =
      μ g h gh hgh :=
  rfl

@[simp]
lemma ofLeftLinear_transportCommIso {p q : Γ} (g : p ⟶ q) (a : H) :
    (ofLeftLinear (H := H) E η μ assoc left_unit right_unit).transportCommIso g a =
      (E g).commActionLeftIso (Discrete.mk a) :=
  rfl

/-- The isomorphism from transport in the lift reconstructed from equivariant functors `E g` to
`E g` is equivariant. -/
instance isLeftLinear_ofLeftLinear_toLiftTransportIso_hom {p q : Γ} (g : p ⟶ q) :
    NatTrans.IsLeftLinear
      (F₁ := (ofLeftLinear (H := H) E η μ assoc left_unit right_unit).toLift.actionTransport g)
      (F₂ := E g)
      ((ofLeftLinear (H := H) E η μ assoc left_unit right_unit).toLiftTransportIso g).hom
      (Discrete H) :=
  -- The lineators of transport are by definition the components of `transportCommIso`, see
  -- `actionTransport_δₗ`, and those of `E g` are the components of the commuting isomorphisms of
  -- `ofLeftLinear`, see `ofLeftLinear_transportCommIso`.
  .of_app_comp_δₗ _ fun a X ↦
    (congrArg (_ ≫ ·) ((E g).commActionLeftIso_hom_app a X).symm).trans
      ((ofLeftLinear E η μ assoc left_unit
        right_unit).toLiftTransportIso_hom_app_comp_transportCommIso g a.as X)

end NormalizedTransport

section Linear

variable (R : Type*) [Semiring R] [∀ p, Preadditive (C p)] [∀ p, CategoryTheory.Linear R (C p)]

/-- If the lift is scalar-linear, so are its equivariant transport functors. -/
instance linear_actionTransport [IsLinear R L] {p q : Γ} (g : p ⟶ q) :
    (L.actionTransport g).Linear R := by
  rw [actionTransport_eq_transport]
  exact IsLinear.linear_transport g

end Linear

end TauCeti.EquivariantGroupoidLift
