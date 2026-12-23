/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.MapActions
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Basic

/-!
# Pulling back equivariant lifts along identities and composites

Let `L : EquivariantGroupoidLift Γ actions` be a coherent equivariant lift of a family of
categorical actions of a monoid `H` along a category `Γ`. Pulling `L` back along functors into `Γ`
is functorial up to equivalence of lifts. The joint pseudofunctor of `L.pullback (𝟭 Γ)` is the
composite of `L.joint` with an identity functor, and that of `(L.pullback ψ).pullback χ` is an
iterated composite with `ψ × 𝟭` and `χ × 𝟭`. These differ from `L.joint` and from the composite with
`(χ ⋙ ψ) × 𝟭` by strong transformations with identity components
(`Pseudofunctor.pullbackIdHom`, `Pseudofunctor.pullbackCompInv`).

This file promotes them to morphisms of lifts `L.pullbackIdHom` and `L.pullbackCompInv ψ χ`, and
their inverses `Pseudofunctor.pullbackIdInv` and `Pseudofunctor.pullbackCompHom` to morphisms of
lifts `L.pullbackIdInv` and `L.pullbackCompHom ψ χ` in the other direction. The
prescribed actions of source and target agree definitionally, and compatibility with the fiber
comparisons is that of the comparisons `Pseudofunctor.restrictFiberPullback` of strict fibers with
identities and composites. It also shows that pulling back commutes with changing the prescribed
actions along equivariant equivalences (`L.mapActionsPullbackHom`). Every morphism of lifts is an
equivalence (`TauCeti.EquivariantGroupoidLift.Hom.equivalence`), so these are equivalences in the
bicategory of lifts.

Together these comparisons allow a lift to be pulled back along an equivalence and then along its
quasi-inverse, and the result to be compared with the original lift.

## Main declarations

* `TauCeti.EquivariantGroupoidLift.pullbackIdHom`,
  `TauCeti.EquivariantGroupoidLift.pullbackIdInv`: from the pullback along `𝟭 Γ` to `L`, and back;
* `TauCeti.EquivariantGroupoidLift.pullbackCompHom`,
  `TauCeti.EquivariantGroupoidLift.pullbackCompInv`: from the pullback along `χ ⋙ ψ` to the
  iterated pullback along `ψ` and then `χ`, and back;
* `TauCeti.EquivariantGroupoidLift.pullbackIdInvCompHomIso`,
  `TauCeti.EquivariantGroupoidLift.pullbackCompHomCompInvIso`: these pairs are inverse to each other
  up to isomorphism;
* `TauCeti.EquivariantGroupoidLift.mapActionsPullbackHom`: from the pullback of `L` with prescribed
  actions changed by the reindexed `φ` to the pullback of `L.mapActions φ hφ`.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055), Chapter 4: strong transformations and
  modifications.
* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007), §10.1: families of local categories over
  the groupoid of local Langlands parameters, and their descent to local systems.
-/

public section

universe w v u₄ v₄ u₃ v₃ u₂ v₁ u₁

namespace TauCeti.EquivariantGroupoidLift

open CategoryTheory Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H]
  {actions : Γ → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
  (L : EquivariantGroupoidLift Γ actions)

/-! ### Unitor and associator identities

The values of a pulled-back joint pseudofunctor are those of `L` only up to unfolding, so the
components below are computed in an arbitrary bicategory and applied by unification. -/

section Coherence

variable {B : Type*} [Bicategory B] {a b : B} (c : a ⟶ b)

private lemma associator_conj_id_whiskerRight {m : 𝟙 a ≫ 𝟙 a ⟶ 𝟙 a ≫ 𝟙 a} (hm : m = 𝟙 _) :
    (α_ (𝟙 a) (𝟙 a) c).inv ≫ m ▷ c ≫ (α_ (𝟙 a) (𝟙 a) c).hom = 𝟙 _ := by
  simp [hm]

private lemma whiskerLeft_id_comp_leftUnitor {n : 𝟙 a ≫ c ⟶ 𝟙 a ≫ c} (hn : n = 𝟙 _) :
    𝟙 a ◁ n ≫ (α_ (𝟙 a) (𝟙 a) c).inv ≫ (λ_ (𝟙 a)).hom ▷ c ≫ (λ_ c).hom =
      (λ_ (𝟙 a ≫ c)).hom ≫ (λ_ c).hom := by
  simp [hn]

private lemma leftUnitor_inv_comp_whiskerLeft_id {n : 𝟙 a ≫ c ⟶ 𝟙 a ≫ c} (hn : n = 𝟙 _) :
    (λ_ c).inv ≫ (λ_ (𝟙 a)).inv ▷ c ≫ (α_ (𝟙 a) (𝟙 a) c).hom ≫ 𝟙 a ◁ n =
      (λ_ c).inv ≫ (λ_ (𝟙 a ≫ c)).inv := by
  simp [hn]

end Coherence

/-- The morphism of lifts from the pullback of `L` along `𝟭 Γ` to `L`. Its joint transformation and
its fiber isomorphisms have identity components. -/
-- Exposed so that the joint transformation is definitionally `L.joint.pullbackIdHom`, which the
-- component lemmas below require.
@[expose] noncomputable def pullbackIdHom : (L.pullback (𝟭 Γ)).Hom L where
  joint := L.joint.pullbackIdHom
  fiberIso p := whiskerRightIso (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w})
    (L.joint.restrictFiberPullbackId p) (L.comparison p)

@[simp]
lemma pullbackIdHom_joint : L.pullbackIdHom.joint = L.joint.pullbackIdHom :=
  (rfl)

@[simp]
lemma pullbackIdHom_fiberIso_hom_as_app (p : Γ) (a : LocallyDiscrete (SingleObj H)) :
    (L.pullbackIdHom.fiberIso p).hom.as.app a =
      𝟙 (𝟙 (L.joint.obj ⟨(p, a.as)⟩) ≫ (L.comparison p).app a) :=
  -- The component of a whiskered modification is the whiskered component, by definition.
  (congrArg (· ▷ (L.comparison p).app a)
    (Pseudofunctor.restrictFiberPullbackId_hom_as_app L.joint p a)).trans (id_whiskerRight _ _)

@[simp]
lemma pullbackIdHom_fiberIso_inv_as_app (p : Γ) (a : LocallyDiscrete (SingleObj H)) :
    (L.pullbackIdHom.fiberIso p).inv.as.app a =
      𝟙 (𝟙 (L.joint.obj ⟨(p, a.as)⟩) ≫ (L.comparison p).app a) :=
  -- As for `pullbackIdHom_fiberIso_hom_as_app`.
  (congrArg (· ▷ (L.comparison p).app a)
    (Pseudofunctor.restrictFiberPullbackId_inv_as_app L.joint p a)).trans (id_whiskerRight _ _)

lemma pullbackIdHom_fiberFunctorIso_hom_app (p : Γ) (Y : L.jointFiber p) :
    (L.pullbackIdHom.fiberFunctorIso p).hom.app Y = 𝟙 ((L.fiberEquivalence p).functor.obj Y) :=
  -- In `Cat`, identity `2`-cells, unitors and associators have identity components, and
  -- `(𝟙 _ ≫ F).toFunctor.obj Y` is `F.toFunctor.obj Y` by definition.
  (L.pullbackIdHom.fiberFunctorIso_hom_app p Y).trans
    (congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackIdHom_fiberIso_hom_as_app p ⟨SingleObj.star H⟩))

lemma pullbackIdHom_fiberFunctorIso_inv_app (p : Γ) (Y : L.jointFiber p) :
    (L.pullbackIdHom.fiberFunctorIso p).inv.app Y = 𝟙 ((L.fiberEquivalence p).functor.obj Y) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  (L.pullbackIdHom.fiberFunctorIso_inv_app p Y).trans
    (congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackIdHom_fiberIso_inv_as_app p ⟨SingleObj.star H⟩))

/-- The morphism of lifts from `L` to its pullback along `𝟭 Γ`, in the direction opposite to
`L.pullbackIdHom`. Its joint transformation and its fiber isomorphisms have identity components. -/
-- Exposed so that the joint transformation is definitionally `L.joint.pullbackIdInv`, which the
-- component lemmas below require.
@[expose] noncomputable def pullbackIdInv : L.Hom (L.pullback (𝟭 Γ)) :=
  L.pullbackIdHom.ofJointInverse L.joint.pullbackIdInv
    (isoMk (fun x ↦ λ_ (𝟙 (L.joint.obj x)))
      (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor (L.joint.map φ)))

@[simp]
lemma pullbackIdInv_joint : L.pullbackIdInv.joint = L.joint.pullbackIdInv :=
  (rfl)

@[simp]
lemma pullbackIdInv_fiberIso_hom_as_app (p : Γ) (a : LocallyDiscrete (SingleObj H)) :
    (L.pullbackIdInv.fiberIso p).hom.as.app a =
      (λ_ (𝟙 (L.joint.obj ⟨(p, a.as)⟩) ≫ (L.comparison p).app a)).hom ≫
        (λ_ ((L.comparison p).app a)).hom :=
  -- The components of the modification `isoMk` in `pullbackIdInv` are `λ_ (𝟙 _)`, by definition.
  (L.pullbackIdHom.ofJointInverse_fiberIso_hom_as_app _ _ p a).trans
    (whiskerLeft_id_comp_leftUnitor ((L.comparison p).app a)
      (L.pullbackIdHom_fiberIso_inv_as_app p a))

@[simp]
lemma pullbackIdInv_fiberIso_inv_as_app (p : Γ) (a : LocallyDiscrete (SingleObj H)) :
    (L.pullbackIdInv.fiberIso p).inv.as.app a =
      (λ_ ((L.comparison p).app a)).inv ≫
        (λ_ (𝟙 (L.joint.obj ⟨(p, a.as)⟩) ≫ (L.comparison p).app a)).inv :=
  -- As for `pullbackIdInv_fiberIso_hom_as_app`.
  (L.pullbackIdHom.ofJointInverse_fiberIso_inv_as_app _ _ p a).trans
    (leftUnitor_inv_comp_whiskerLeft_id ((L.comparison p).app a)
      (L.pullbackIdHom_fiberIso_hom_as_app p a))

lemma pullbackIdInv_fiberFunctorIso_hom_app (p : Γ) (Y : L.jointFiber p) :
    (L.pullbackIdInv.fiberFunctorIso p).hom.app Y = 𝟙 ((L.fiberEquivalence p).functor.obj Y) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  (L.pullbackIdInv.fiberFunctorIso_hom_app p Y).trans
    ((congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackIdInv_fiberIso_hom_as_app p ⟨SingleObj.star H⟩)).trans (Category.id_comp _))

lemma pullbackIdInv_fiberFunctorIso_inv_app (p : Γ) (Y : L.jointFiber p) :
    (L.pullbackIdInv.fiberFunctorIso p).inv.app Y = 𝟙 ((L.fiberEquivalence p).functor.obj Y) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  (L.pullbackIdInv.fiberFunctorIso_inv_app p Y).trans
    ((congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackIdInv_fiberIso_inv_as_app p ⟨SingleObj.star H⟩)).trans (Category.id_comp _))

/-- `L.pullbackIdInv` followed by `L.pullbackIdHom` is isomorphic to the identity of `L`. Since
every morphism of lifts is an equivalence, the two are inverse to each other up to isomorphism. The
components of the joint modification are unitors. -/
noncomputable def pullbackIdInvCompHomIso : L.pullbackIdInv.comp L.pullbackIdHom ≅ Hom.id L :=
  L.pullbackIdHom.ofJointInverseCompIso _ _

@[simp]
lemma pullbackIdInvCompHomIso_hom_joint_as_app (x : LocallyDiscrete (Γ × SingleObj H)) :
    L.pullbackIdInvCompHomIso.hom.joint.as.app x = (λ_ (𝟙 (L.joint.obj x))).hom :=
  congrArg (fun m : (L.pullbackIdInv.comp L.pullbackIdHom).joint ⟶ (Hom.id L).joint ↦ m.as.app x)
    -- The components of the modification `isoMk` in `pullbackIdInv` are `λ_ (𝟙 _)`, by definition.
    (L.pullbackIdHom.ofJointInverseCompIso_hom_joint _ _)

@[simp]
lemma pullbackIdInvCompHomIso_inv_joint_as_app (x : LocallyDiscrete (Γ × SingleObj H)) :
    L.pullbackIdInvCompHomIso.inv.joint.as.app x = (λ_ (𝟙 (L.joint.obj x))).inv :=
  congrArg (fun m : (Hom.id L).joint ⟶ (L.pullbackIdInv.comp L.pullbackIdHom).joint ↦ m.as.app x)
    -- As for `pullbackIdInvCompHomIso_hom_joint_as_app`.
    (L.pullbackIdHom.ofJointInverseCompIso_inv_joint _ _)

section Comp

variable {Λ : Type u₃} [Category.{v₃} Λ] {Δ : Type u₄} [Category.{v₄} Δ] (ψ : Λ ⥤ Γ) (χ : Δ ⥤ Λ)

/-- The morphism of lifts from the pullback of `L` along `ψ` and then along `χ` to the pullback
along `χ ⋙ ψ`. Its joint transformation and its fiber isomorphisms have identity components. -/
-- Exposed so that the joint transformation is definitionally `Pseudofunctor.pullbackCompInv`,
-- which the component lemmas below require.
@[expose] noncomputable def pullbackCompInv :
    ((L.pullback ψ).pullback χ).Hom (L.pullback (χ ⋙ ψ)) where
  joint := Pseudofunctor.pullbackCompInv (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H)))
    L.joint
  fiberIso l :=
    (associator (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}) _ _ _).symm ≪≫
      whiskerRightIso (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w})
        (L.joint.restrictFiberPullbackComp ψ χ l) (L.comparison (ψ.obj (χ.obj l))) ≪≫
      associator (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}) _ _ _

@[simp]
lemma pullbackCompInv_joint :
    (L.pullbackCompInv ψ χ).joint =
      Pseudofunctor.pullbackCompInv (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H)))
        L.joint :=
  (rfl)

@[simp]
lemma pullbackCompInv_fiberIso_hom_as_app (l : Δ) (a : LocallyDiscrete (SingleObj H)) :
    ((L.pullbackCompInv ψ χ).fiberIso l).hom.as.app a =
      𝟙 (𝟙 (L.joint.obj ⟨(ψ.obj (χ.obj l), a.as)⟩) ≫ 𝟙 _ ≫
        (L.comparison (ψ.obj (χ.obj l))).app a) :=
  -- The components of whiskered modifications and of associators of strong transformations are
  -- whiskered components and associators, by definition.
  associator_conj_id_whiskerRight ((L.comparison (ψ.obj (χ.obj l))).app a)
    (L.joint.restrictFiberPullbackComp_hom_as_app ψ χ l a)

@[simp]
lemma pullbackCompInv_fiberIso_inv_as_app (l : Δ) (a : LocallyDiscrete (SingleObj H)) :
    ((L.pullbackCompInv ψ χ).fiberIso l).inv.as.app a =
      𝟙 (𝟙 (L.joint.obj ⟨(ψ.obj (χ.obj l), a.as)⟩) ≫ 𝟙 _ ≫
        (L.comparison (ψ.obj (χ.obj l))).app a) :=
  -- As for `pullbackCompInv_fiberIso_hom_as_app`.
  (Category.assoc _ _ _).trans
    (associator_conj_id_whiskerRight ((L.comparison (ψ.obj (χ.obj l))).app a)
      (L.joint.restrictFiberPullbackComp_inv_as_app ψ χ l a))

lemma pullbackCompInv_fiberFunctorIso_hom_app (l : Δ) (Y : L.jointFiber (ψ.obj (χ.obj l))) :
    ((L.pullbackCompInv ψ χ).fiberFunctorIso l).hom.app Y =
      𝟙 ((L.fiberEquivalence (ψ.obj (χ.obj l))).functor.obj Y) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  ((L.pullbackCompInv ψ χ).fiberFunctorIso_hom_app l Y).trans
    (congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackCompInv_fiberIso_hom_as_app ψ χ l ⟨SingleObj.star H⟩))

lemma pullbackCompInv_fiberFunctorIso_inv_app (l : Δ) (Y : L.jointFiber (ψ.obj (χ.obj l))) :
    ((L.pullbackCompInv ψ χ).fiberFunctorIso l).inv.app Y =
      𝟙 ((L.fiberEquivalence (ψ.obj (χ.obj l))).functor.obj Y) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  ((L.pullbackCompInv ψ χ).fiberFunctorIso_inv_app l Y).trans
    (congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackCompInv_fiberIso_inv_as_app ψ χ l ⟨SingleObj.star H⟩))

/-- The morphism of lifts from the pullback of `L` along `χ ⋙ ψ` to the pullback along `ψ` and then
along `χ`, in the direction opposite to `L.pullbackCompInv ψ χ`. Its joint transformation and its
fiber isomorphisms have identity components. -/
-- Exposed so that the joint transformation is definitionally `Pseudofunctor.pullbackCompHom`,
-- which the component lemmas below require.
@[expose] noncomputable def pullbackCompHom :
    (L.pullback (χ ⋙ ψ)).Hom ((L.pullback ψ).pullback χ) :=
  (L.pullbackCompInv ψ χ).ofJointInverse
    (Pseudofunctor.pullbackCompHom (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H))) L.joint)
    (Pseudofunctor.pullbackCompEquiv (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H)))
      L.joint).unit.symm

@[simp]
lemma pullbackCompHom_joint :
    (L.pullbackCompHom ψ χ).joint =
      Pseudofunctor.pullbackCompHom (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H)))
        L.joint :=
  (rfl)

@[simp]
lemma pullbackCompHom_fiberIso_hom_as_app (l : Δ) (a : LocallyDiscrete (SingleObj H)) :
    ((L.pullbackCompHom ψ χ).fiberIso l).hom.as.app a =
      (λ_ (𝟙 (L.joint.obj ⟨(ψ.obj (χ.obj l), a.as)⟩) ≫ 𝟙 _ ≫
        (L.comparison (ψ.obj (χ.obj l))).app a)).hom ≫
          (λ_ (𝟙 _ ≫ (L.comparison (ψ.obj (χ.obj l))).app a)).hom :=
  -- The components of the unit of `Pseudofunctor.pullbackCompEquiv` are the inverses of the unitors
  -- `λ_ (𝟙 _)`, by definition.
  ((L.pullbackCompInv ψ χ).ofJointInverse_fiberIso_hom_as_app _ _ l a).trans
    (whiskerLeft_id_comp_leftUnitor (𝟙 _ ≫ (L.comparison (ψ.obj (χ.obj l))).app a)
      (L.pullbackCompInv_fiberIso_inv_as_app ψ χ l a))

@[simp]
lemma pullbackCompHom_fiberIso_inv_as_app (l : Δ) (a : LocallyDiscrete (SingleObj H)) :
    ((L.pullbackCompHom ψ χ).fiberIso l).inv.as.app a =
      (λ_ (𝟙 (L.joint.obj ⟨(ψ.obj (χ.obj l), a.as)⟩) ≫
        (L.comparison (ψ.obj (χ.obj l))).app a)).inv ≫
          (λ_ (𝟙 _ ≫ 𝟙 _ ≫ (L.comparison (ψ.obj (χ.obj l))).app a)).inv :=
  -- As for `pullbackCompHom_fiberIso_hom_as_app`.
  ((L.pullbackCompInv ψ χ).ofJointInverse_fiberIso_inv_as_app _ _ l a).trans
    (leftUnitor_inv_comp_whiskerLeft_id (𝟙 _ ≫ (L.comparison (ψ.obj (χ.obj l))).app a)
      (L.pullbackCompInv_fiberIso_hom_as_app ψ χ l a))

lemma pullbackCompHom_fiberFunctorIso_hom_app (l : Δ) (Y : L.jointFiber (ψ.obj (χ.obj l))) :
    ((L.pullbackCompHom ψ χ).fiberFunctorIso l).hom.app Y =
      𝟙 ((L.fiberEquivalence (ψ.obj (χ.obj l))).functor.obj Y) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  ((L.pullbackCompHom ψ χ).fiberFunctorIso_hom_app l Y).trans
    ((congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackCompHom_fiberIso_hom_as_app ψ χ l ⟨SingleObj.star H⟩)).trans
        (Category.id_comp _))

lemma pullbackCompHom_fiberFunctorIso_inv_app (l : Δ) (Y : L.jointFiber (ψ.obj (χ.obj l))) :
    ((L.pullbackCompHom ψ χ).fiberFunctorIso l).inv.app Y =
      𝟙 ((L.fiberEquivalence (ψ.obj (χ.obj l))).functor.obj Y) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  ((L.pullbackCompHom ψ χ).fiberFunctorIso_inv_app l Y).trans
    ((congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackCompHom_fiberIso_inv_as_app ψ χ l ⟨SingleObj.star H⟩)).trans
        (Category.id_comp _))

/-- `L.pullbackCompHom ψ χ` followed by `L.pullbackCompInv ψ χ` is isomorphic to the identity of the
pullback along `χ ⋙ ψ`. Since every morphism of lifts is an equivalence, the two are inverse to each
other up to isomorphism. The joint modification is that of `Pseudofunctor.pullbackCompEquiv`. -/
noncomputable def pullbackCompHomCompInvIso :
    (L.pullbackCompHom ψ χ).comp (L.pullbackCompInv ψ χ) ≅ Hom.id (L.pullback (χ ⋙ ψ)) :=
  (L.pullbackCompInv ψ χ).ofJointInverseCompIso _ _

@[simp]
lemma pullbackCompHomCompInvIso_hom_joint :
    (L.pullbackCompHomCompInvIso ψ χ).hom.joint =
      (Pseudofunctor.pullbackCompEquiv (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H)))
        L.joint).unit.inv :=
  (L.pullbackCompInv ψ χ).ofJointInverseCompIso_hom_joint _ _

@[simp]
lemma pullbackCompHomCompInvIso_inv_joint :
    (L.pullbackCompHomCompInvIso ψ χ).inv.joint =
      (Pseudofunctor.pullbackCompEquiv (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H)))
        L.joint).unit.hom :=
  (L.pullbackCompInv ψ χ).ofJointInverseCompIso_inv_joint _ _

end Comp

section MapActions

variable {Λ : Type u₃} [Category.{v₃} Λ]
  {actions' : Γ → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
  (φ : ∀ p, actions p ⟶ actions' p)
  (hφ : ∀ p, ((φ p).app ⟨SingleObj.star H⟩).toFunctor.IsEquivalence) (ψ : Λ ⥤ Γ)

/-- Pulling back along `ψ` commutes with changing the prescribed actions by equivariant
equivalences `φ p`: the morphism of lifts with identity joint transformation whose fiber
isomorphisms are associators. -/
-- Exposed so that the joint transformation is definitionally an identity, which the component
-- lemmas below require.
@[expose] noncomputable def mapActionsPullbackHom :
    ((L.pullback ψ).mapActions (fun l ↦ φ (ψ.obj l)) (fun l ↦ hφ (ψ.obj l))).Hom
      ((L.mapActions φ hφ).pullback ψ) :=
  .ofComparisonIso (L.pullback ψ).joint _ _ fun l ↦
    (associator (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w})
      (Pseudofunctor.restrictFiberPullback L.joint ψ l) (L.comparison (ψ.obj l))
        (φ (ψ.obj l))).symm

@[simp]
lemma mapActionsPullbackHom_joint :
    (L.mapActionsPullbackHom φ hφ ψ).joint = 𝟙 (L.pullback ψ).joint :=
  (rfl)

@[simp]
lemma mapActionsPullbackHom_fiberIso_hom_as_app (l : Λ) (a : LocallyDiscrete (SingleObj H)) :
    ((L.mapActionsPullbackHom φ hφ ψ).fiberIso l).hom.as.app a =
      (λ_ _).hom ≫ (α_ (𝟙 (L.joint.obj ⟨(ψ.obj l, a.as)⟩)) ((L.comparison (ψ.obj l)).app a)
        ((φ (ψ.obj l)).app a)).inv :=
  -- The components of the associator of strong transformations are associators, and the component
  -- of `Pseudofunctor.restrictFiberPullback L.joint ψ l` at `a` is an identity, by definition.
  Hom.ofComparisonIso_fiberIso_hom_as_app (L.pullback ψ).joint _ _ _ l a

@[simp]
lemma mapActionsPullbackHom_fiberIso_inv_as_app (l : Λ) (a : LocallyDiscrete (SingleObj H)) :
    ((L.mapActionsPullbackHom φ hφ ψ).fiberIso l).inv.as.app a =
      (α_ (𝟙 (L.joint.obj ⟨(ψ.obj l, a.as)⟩)) ((L.comparison (ψ.obj l)).app a)
        ((φ (ψ.obj l)).app a)).hom ≫ (λ_ _).inv :=
  -- As for `mapActionsPullbackHom_fiberIso_hom_as_app`.
  Hom.ofComparisonIso_fiberIso_inv_as_app (L.pullback ψ).joint _ _ _ l a

lemma mapActionsPullbackHom_fiberFunctorIso_hom_app (l : Λ) (Y : L.jointFiber (ψ.obj l)) :
    ((L.mapActionsPullbackHom φ hφ ψ).fiberFunctorIso l).hom.app Y =
      𝟙 (((φ (ψ.obj l)).app ⟨SingleObj.star H⟩).toFunctor.obj
        ((L.fiberEquivalence (ψ.obj l)).functor.obj Y)) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  Hom.ofComparisonIso_fiberFunctorIso_hom_app (L.pullback ψ).joint _ _ _ l Y

lemma mapActionsPullbackHom_fiberFunctorIso_inv_app (l : Λ) (Y : L.jointFiber (ψ.obj l)) :
    ((L.mapActionsPullbackHom φ hφ ψ).fiberFunctorIso l).inv.app Y =
      𝟙 (((φ (ψ.obj l)).app ⟨SingleObj.star H⟩).toFunctor.obj
        ((L.fiberEquivalence (ψ.obj l)).functor.obj Y)) :=
  -- As for `pullbackIdHom_fiberFunctorIso_hom_app`.
  Hom.ofComparisonIso_fiberFunctorIso_inv_app (L.pullback ψ).joint _ _ _ l Y

end MapActions

end TauCeti.EquivariantGroupoidLift
