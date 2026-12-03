/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.MapActions
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.EquivariantTransport
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

/-!
# Pulling back an equivariant lift along isomorphic functors

Let `L : EquivariantGroupoidLift Γ actions` be a coherent equivariant lift of a family of
categorical actions of a monoid `H` along a category `Γ`, and let `α : ψ ≅ ψ'` be a natural
isomorphism of functors `Λ ⥤ Γ`. The pullbacks `L.pullback ψ` and `L.pullback ψ'` are lifts of
the different families of actions `actions (ψ l)` and `actions (ψ' l)`. The lift `L` itself
compares these: its equivariant transport along `α.hom.app l` is an equivariant equivalence
`actions (ψ l) ⟶ actions (ψ' l)`. Changing the prescribed actions of `L.pullback ψ` along these
equivalences gives the lift `L.pullbackMapActions α` of `actions (ψ' l)`, whose fiber comparison at
`l` is the fiber comparison of `L` at `ψ l` followed by the transport functor of `L` along
`α.hom.app l`.

This file constructs a morphism of lifts `L.pullbackMapActionsHom α` from `L.pullbackMapActions α`
to `L.pullback ψ'`. Its joint strong transformation is the one induced by the natural
isomorphism `α × 𝟙` between the functors `ψ × 𝟭` and `ψ' × 𝟭` of
`Λ × SingleObj H`, whose components are the joint functors `F (α.hom.app l, 1)`. Its fiber
isomorphism at `l` is the unit of the fiber comparison of `L` at `ψ l`; that it is a modification,
that is compatible with the actions of `H`, is the compatibility of the isomorphisms commuting
transport with the actions with the naturality isomorphisms of the fiber comparisons.

Since every morphism of lifts is an equivalence in the bicategory of lifts
(`TauCeti.EquivariantGroupoidLift.Hom.equivalence`), the two pullbacks are equivalent once their
prescribed actions are identified along the transport of `L`. In particular, when a lift is
descended along an equivalence of parameter groupoids by pulling it back along a quasi-inverse,
two quasi-inverses `e.inverse` and `e'.inverse` of the same functor are isomorphic
(`CategoryTheory.Iso.isoInverseOfIsoFunctor`), and the two descents are equivalent up to
this change of prescribed actions: the descent is independent of the choice of quasi-inverse.

## Main declarations

* `TauCeti.EquivariantGroupoidLift.pullbackMapActions`: the pullback along `ψ`, with prescribed
  actions moved along the transport of `L` to those of the pullback along `ψ'`;
* `TauCeti.EquivariantGroupoidLift.pullbackMapActionsHom`: the morphism of lifts from it to the
  pullback along `ψ'`.

## References

* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007), §10.1: families of local categories over
  the groupoid of local Langlands parameters, and their descent to local systems.
* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055), Chapter 4: strong transformations and
  modifications.
-/

public section

universe w v u₃ v₃ u₂ v₁ u₁

namespace TauCeti.EquivariantGroupoidLift

open CategoryTheory Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H]
  {Λ : Type u₃} [Category.{v₃} Λ]
  {actions : Γ → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
  (L : EquivariantGroupoidLift Γ actions) {ψ ψ' : Λ ⥤ Γ} (α : ψ ≅ ψ')

/-- The pullback of `L` along `ψ`, with its prescribed actions `actions (ψ l)` moved to
`actions (ψ' l)` along the equivariant transport of `L` along `α.hom.app l`. Its fiber comparison
at `l` is the fiber comparison of `L` at `ψ l` followed by `L.transport (α.hom.app l)`. -/
-- Exposed so that the joint pseudofunctor and fiber comparisons of `L.pullbackMapActions α` are
-- definitionally those of `L.pullback ψ` followed by transport, as the statements of
-- `pullbackMapActions_comparison` and `pullbackMapActionsHom` require.
@[expose] noncomputable def pullbackMapActions :
    EquivariantGroupoidLift Λ (fun l ↦ actions (ψ'.obj l)) :=
  (L.pullback ψ).mapActions
    (fun l ↦ L.normalizedTransport.transportStrongTrans (α.hom.app l))
    (fun l ↦ by
      rw [NormalizedTransport.transportStrongTrans_app, Functor.toCatHom_toFunctor,
        normalizedTransport_transport]
      infer_instance)

@[simp]
lemma pullbackMapActions_joint :
    (L.pullbackMapActions α).joint = (ψ.prod (𝟭 (SingleObj H))).toPseudofunctor.comp L.joint :=
  (rfl)

@[simp]
lemma pullbackMapActions_comparison (l : Λ) :
    (L.pullbackMapActions α).comparison l =
      (L.pullback ψ).comparison l ≫ L.normalizedTransport.transportStrongTrans (α.hom.app l) :=
  (rfl)

@[simp]
lemma pullbackMapActions_fiberEquivalence_functor (l : Λ) :
    ((L.pullbackMapActions α).fiberEquivalence l).functor =
      (L.fiberEquivalence (ψ.obj l)).functor ⋙ L.transport (α.hom.app l) :=
  (rfl)

/-- The naturality isomorphisms of the fiber comparisons of `L.pullbackMapActions α` are those of
the pullback along `ψ`, followed by the isomorphisms commuting transport along `α.hom.app l` with
the actions. -/
lemma pullbackMapActions_comparisonNaturality_hom_app (l : Λ)
    (a : SingleObj.star H ⟶ SingleObj.star H) (Y : (L.pullbackMapActions α).jointFiber l) :
    ((L.pullbackMapActions α).comparisonNaturality l a).hom.app Y =
      (L.transport (α.hom.app l)).map (((L.pullback ψ).comparisonNaturality l a).hom.app Y) ≫
        (L.transportCommIso (α.hom.app l) a).hom.app
          ((L.fiberEquivalence (ψ.obj l)).functor.obj Y) := by
  have h := Pseudofunctor.StrongTrans.comp_naturality_hom_app ((L.pullback ψ).comparison l)
    (L.normalizedTransport.transportStrongTrans (α.hom.app l)) a.toLoc Y
  rw [NormalizedTransport.transportStrongTrans_naturality_hom_app,
    normalizedTransport_transportCommIso] at h
  -- The comparison of `L.pullbackMapActions α` is by definition that of `L.pullback ψ` followed by
  -- the transport strong transformation, whose component functor is `L.transport (α.hom.app l)`.
  exact ((L.pullbackMapActions α).comparisonNaturality_hom_app l a Y).trans (h.trans
    (congrArg (· ≫ _) (congrArg (L.transport (α.hom.app l)).map
      ((L.pullback ψ).comparisonNaturality_hom_app l a Y).symm)))

/-- On the image of the fiber comparison, the isomorphism commuting transport along `g` with the
action of `a` is the commuting isomorphism of the joint functors, conjugated by the unit of the
fiber comparison and by the naturality isomorphisms of the fiber comparisons at `p` and `q`. -/
private lemma unit_comp_transport_map_comparisonNaturality_comp_transportCommIso {p q : Γ}
    (g : p ⟶ q) (a : SingleObj.star H ⟶ SingleObj.star H) (Y : L.jointFiber p) :
    (L.fiberEquivalence q).functor.map ((L.jointMap g).map
        ((L.fiberEquivalence p).unit.app ((L.jointAct p a).obj Y))) ≫
      (L.transport g).map ((L.comparisonNaturality p a).hom.app Y) ≫
        (L.transportCommIso g a).hom.app ((L.fiberEquivalence p).functor.obj Y) =
    (L.fiberEquivalence q).functor.map ((L.jointActCommIso g a).hom.app Y) ≫
      (L.comparisonNaturality q a).hom.app ((L.jointMap g).obj Y) ≫
        (act actions q a).map ((L.fiberEquivalence q).functor.map ((L.jointMap g).map
          ((L.fiberEquivalence p).unit.app Y))) := by
  have hu : (L.fiberEquivalence p).unit.app ((L.jointAct p a).obj Y) ≫
      (L.fiberEquivalence p).inverse.map ((L.comparisonNaturality p a).hom.app Y) ≫
        (L.actInverseIso p a).hom.app ((L.fiberEquivalence p).functor.obj Y) =
      (L.jointAct p a).map ((L.fiberEquivalence p).unit.app Y) := by
    rw [← cancel_mono ((L.jointAct p a).map ((L.fiberEquivalence p).unitInv.app Y))]
    simp only [Category.assoc, L.inverse_map_comparisonNaturality_hom_app_comp]
    simp [← Functor.map_comp]
  have hκ := (L.jointActCommIso g a).hom.naturality ((L.fiberEquivalence p).unit.app Y)
  have hc := (L.comparisonNaturality q a).hom.naturality
    ((L.jointMap g).map ((L.fiberEquivalence p).unit.app Y))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hκ hc
  calc _ = (L.fiberEquivalence q).functor.map ((L.jointMap g).map
          ((L.fiberEquivalence p).unit.app ((L.jointAct p a).obj Y) ≫
            (L.fiberEquivalence p).inverse.map ((L.comparisonNaturality p a).hom.app Y) ≫
              (L.actInverseIso p a).hom.app ((L.fiberEquivalence p).functor.obj Y)) ≫
            (L.jointActCommIso g a).hom.app
              ((L.fiberEquivalence p).inverse.obj ((L.fiberEquivalence p).functor.obj Y))) ≫
          (L.comparisonNaturality q a).hom.app ((L.jointMap g).obj
            ((L.fiberEquivalence p).inverse.obj ((L.fiberEquivalence p).functor.obj Y))) := by
        simp only [transport_map, transportCommIso_hom_app, Functor.map_comp, Category.assoc]
        -- The two sides now agree up to the presentation of the objects of the transported
        -- fibers, which `transport_obj` and `act` give only up to unfolding.
        rfl
    _ = _ := by rw [hu, hκ, Functor.map_comp, Category.assoc, hc]

/-- `unit_comp_transport_map_comparisonNaturality_comp_transportCommIso` with the source and target
of the action functors replaced by equal objects, as they occur for a pulled-back lift. -/
private lemma unit_comp_transport_map_comparisonNaturality_comp_transportCommIso_of_eq {p q : Γ}
    (g : p ⟶ q) (a : SingleObj.star H ⟶ SingleObj.star H) (Y Z : L.jointFiber p)
    (hZ : Z = (L.jointAct p a).obj Y) (W : L.jointFiber q)
    (hW : (L.jointAct q a).obj ((L.jointMap g).obj Y) = W) :
    (L.fiberEquivalence q).functor.map ((L.jointMap g).map ((L.fiberEquivalence p).unit.app Z)) ≫
      (L.transport g).map ((L.fiberEquivalence p).functor.map (eqToHom hZ) ≫
        (L.comparisonNaturality p a).hom.app Y) ≫
        (L.transportCommIso g a).hom.app ((L.fiberEquivalence p).functor.obj Y) =
    ((L.fiberEquivalence q).functor.map ((L.jointMap g).map (eqToHom hZ) ≫
        (L.jointActCommIso g a).hom.app Y ≫ eqToHom hW) ≫
      (L.fiberEquivalence q).functor.map (eqToHom hW.symm) ≫
        (L.comparisonNaturality q a).hom.app ((L.jointMap g).obj Y)) ≫
      (act actions q a).map ((L.fiberEquivalence q).functor.map ((L.jointMap g).map
        ((L.fiberEquivalence p).unit.app Y))) := by
  subst hZ hW
  simpa using L.unit_comp_transport_map_comparisonNaturality_comp_transportCommIso g a Y

/-- The joint strong transformation of `L.pullbackMapActionsHom α`, from the joint pseudofunctor
of the pullback along `ψ` to that of the pullback along `ψ'`, induced by the natural isomorphism
`α × 𝟙` of `ψ × 𝟭` and `ψ' × 𝟭`. Its component at `(l, ⋆)` is the joint functor
`F (α.hom.app l, 1)`. -/
noncomputable abbrev pullbackMapActionsJoint :
    (L.pullbackMapActions α).joint ⟶ (L.pullback ψ').joint :=
  L.joint.mapNatTrans (NatTrans.prod α.hom (𝟙 (𝟭 (SingleObj H))))

/-- The component of the fiber isomorphism of `L.pullbackMapActionsHom α` at `l`: the unit of the
fiber comparison of `L` at `ψ l`, whiskered by `F (α.hom.app l, 1)` and the fiber comparison of `L`
at `ψ' l`. -/
noncomputable def pullbackMapActionsFiberIsoApp (l : Λ) (a : LocallyDiscrete (SingleObj H)) :
    ((Prod.sectR l (SingleObj H)).toPseudofunctor.whiskerLeft (L.pullbackMapActionsJoint α) ≫
      (L.pullback ψ').comparison l).app a ≅ ((L.pullbackMapActions α).comparison l).app a :=
  Cat.Hom.isoMk (Functor.isoWhiskerRight (L.fiberEquivalence (ψ.obj l)).unitIso
    (L.jointMap (α.hom.app l) ⋙ (L.fiberEquivalence (ψ'.obj l)).functor))

/-- The naturality isomorphism of `pullbackMapActionsJoint`, restricted to the fiber over `l`, at
the action of `a`: the commuting isomorphism of the joint functors of `L` along `α.hom.app l`,
after identifying `ψ.map (𝟙 l)` and `ψ'.map (𝟙 l)` with identities. -/
private lemma whiskerLeft_pullbackMapActionsJoint_naturality_hom_app (l : Λ)
    (a : SingleObj.star H ⟶ SingleObj.star H) (Y : L.jointFiber (ψ.obj l)) :
    (((Prod.sectR l (SingleObj H)).toPseudofunctor.whiskerLeft
        (L.pullbackMapActionsJoint α)).naturality a.toLoc).hom.toNatTrans.app Y =
      (L.jointMap (α.hom.app l)).map (eqToHom (by rw [ψ.map_id] :
          (L.joint.map (ψ.map (𝟙 l) ×ₘ a).toLoc).toFunctor.obj Y =
            (L.jointAct (ψ.obj l) a).obj Y)) ≫
        (L.jointActCommIso (α.hom.app l) a).hom.app Y ≫ eqToHom (by rw [ψ'.map_id] :
          (L.jointAct (ψ'.obj l) a).obj ((L.jointMap (α.hom.app l)).obj Y) =
            (L.joint.map (ψ'.map (𝟙 l) ×ₘ a).toLoc).toFunctor.obj
              ((L.jointMap (α.hom.app l)).obj Y)) := by
  rw [Pseudofunctor.whiskerLeft_naturality, Pseudofunctor.mapNatTrans_naturality]
  have hsq := L.joint.isoMapOfCommSq_eq
    (CommSq.mk ((NatTrans.prod α.hom (𝟙 (𝟭 (SingleObj H)))).naturality
      (𝟙 l ×ₘ a))).toLoc (α.hom.app l ×ₘ a).toLoc
    (by simp [← Quiver.Hom.comp_toLoc])
  exact (congrArg (fun φ ↦ φ.hom.toNatTrans.app Y) hsq).trans
    (L.mapComp'_inv_comp_mapComp'_hom_app (α.hom.app l) _ _ (ψ.map_id l) (ψ'.map_id l) a Y)

/-- The components `pullbackMapActionsFiberIsoApp` are compatible with the actions of `H`, so that
they form an invertible modification between the two strong transformations from the restriction
of the joint pseudofunctor of `L.pullbackMapActions α` to the fiber over `l` to `actions (ψ' l)`. -/
lemma pullbackMapActionsFiberIsoApp_naturality (l : Λ) {a b : LocallyDiscrete (SingleObj H)}
    (f : a ⟶ b) :
    ((Prod.sectR l (SingleObj H)).toPseudofunctor.comp (L.pullbackMapActions α).joint).map f ◁
        (L.pullbackMapActionsFiberIsoApp α l b).hom ≫
          (((L.pullbackMapActions α).comparison l).naturality f).hom =
      (((Prod.sectR l (SingleObj H)).toPseudofunctor.whiskerLeft (L.pullbackMapActionsJoint α) ≫
          (L.pullback ψ').comparison l).naturality f).hom ≫
        (L.pullbackMapActionsFiberIsoApp α l a).hom ▷ (actions (ψ'.obj l)).map f := by
  obtain ⟨⟨⟩⟩ := a
  obtain ⟨⟨⟩⟩ := b
  obtain ⟨f⟩ := f
  ext Y
  -- Express both naturality isomorphisms through those of `L`, at the object `Y` of
  -- `L.jointFiber (ψ.obj l)`.
  have hθ := ((L.pullbackMapActions α).comparisonNaturality_hom_app l f Y).symm.trans
    (L.pullbackMapActions_comparisonNaturality_hom_app α l f Y)
  have hψ := L.pullback_comparisonNaturality_hom_app ψ l f Y
  have hψ' := ((L.pullback ψ').comparisonNaturality_hom_app l f
      ((L.jointMap (α.hom.app l)).obj Y)).symm.trans
    (L.pullback_comparisonNaturality_hom_app ψ' l f ((L.jointMap (α.hom.app l)).obj Y))
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  -- The goal writes the arrow of `LocallyDiscrete (SingleObj H)` as `⟨f⟩` rather than `f.toLoc`,
  -- so the rewrites match only up to unfolding `Quiver.Hom.toLoc`.
  erw [hθ, L.whiskerLeft_pullbackMapActionsJoint_naturality_hom_app α l f Y, hψ, hψ']
  exact L.unit_comp_transport_map_comparisonNaturality_comp_transportCommIso_of_eq
    (α.hom.app l) f Y _ _ _ _

/-- The morphism of lifts from the pullback along `ψ`, with prescribed actions moved along the
transport of `L` by `L.pullbackMapActions α`, to the pullback along `ψ'`. Its joint strong
transformation `pullbackMapActionsJoint` is induced by `α × 𝟙`, and its fiber isomorphism at `l`
has component the unit of the fiber comparison of `L` at `ψ l`, whiskered by `F (α.hom.app l, 1)`
and the fiber comparison of `L` at `ψ' l`. Composing with `Hom.equivalence`, the two lifts are
equivalent in the bicategory of lifts of `actions (ψ' l)`. -/
-- Exposed so that the joint transformation and the endpoints of the fiber isomorphisms reduce to
-- `pullbackMapActionsJoint` and to the fiber comparisons, as the component lemmas below require.
@[expose] noncomputable def pullbackMapActionsHom :
    (L.pullbackMapActions α).Hom (L.pullback ψ') where
  joint := L.pullbackMapActionsJoint α
  fiberIso l :=
    isoMk (L.pullbackMapActionsFiberIsoApp α l) (L.pullbackMapActionsFiberIsoApp_naturality α l)

@[simp]
lemma pullbackMapActionsHom_joint :
    (L.pullbackMapActionsHom α).joint = L.pullbackMapActionsJoint α :=
  (rfl)

@[simp]
lemma pullbackMapActionsHom_fiberIso_hom_as_app_toNatTrans_app (l : Λ)
    (a : LocallyDiscrete (SingleObj H)) (Y : L.jointFiber (ψ.obj l)) :
    (((L.pullbackMapActionsHom α).fiberIso l).hom.as.app a).toNatTrans.app Y =
      (L.fiberEquivalence (ψ'.obj l)).functor.map
        ((L.jointMap (α.hom.app l)).map ((L.fiberEquivalence (ψ.obj l)).unit.app Y)) :=
  (rfl)

@[simp]
lemma pullbackMapActionsHom_fiberIso_inv_as_app_toNatTrans_app (l : Λ)
    (a : LocallyDiscrete (SingleObj H)) (Y : L.jointFiber (ψ.obj l)) :
    (((L.pullbackMapActionsHom α).fiberIso l).inv.as.app a).toNatTrans.app Y =
      (L.fiberEquivalence (ψ'.obj l)).functor.map
        ((L.jointMap (α.hom.app l)).map ((L.fiberEquivalence (ψ.obj l)).unitInv.app Y)) :=
  (rfl)

end TauCeti.EquivariantGroupoidLift
