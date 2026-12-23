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

This file promotes them to morphisms of lifts `L.pullbackIdHom` and `L.pullbackCompHom ψ χ`. The
prescribed actions of source and target agree definitionally, and compatibility with the fiber
comparisons is that of the comparisons `Pseudofunctor.restrictFiberPullback` of strict fibers with
identities and composites. It also shows that pulling back commutes with changing the prescribed
actions along equivariant equivalences (`L.mapActionsPullbackHom`). Every morphism of lifts is an
equivalence (`TauCeti.EquivariantGroupoidLift.Hom.equivalence`), so these are equivalences in the
bicategory of lifts.

Together these comparisons allow a lift to be pulled back along an equivalence and then along its
quasi-inverse, and the result to be compared with the original lift.

## Main declarations

* `TauCeti.EquivariantGroupoidLift.pullbackIdHom`: from the pullback along `𝟭 Γ` to `L`;
* `TauCeti.EquivariantGroupoidLift.pullbackCompHom`: from the iterated pullback along `ψ` and then
  `χ` to the pullback along `χ ⋙ ψ`;
* `TauCeti.EquivariantGroupoidLift.mapActionsPullbackHom`: from the pullback of
  `L.mapActions φ hφ` to the pullback of `L` with prescribed actions changed by the reindexed `φ`.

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
  (congrArg (· ▷ (L.comparison p).app a)
    (Pseudofunctor.restrictFiberPullbackId_hom_as_app L.joint p a)).trans (id_whiskerRight _ _)

@[simp]
lemma pullbackIdHom_fiberIso_inv_as_app (p : Γ) (a : LocallyDiscrete (SingleObj H)) :
    (L.pullbackIdHom.fiberIso p).inv.as.app a =
      𝟙 (𝟙 (L.joint.obj ⟨(p, a.as)⟩) ≫ (L.comparison p).app a) :=
  (congrArg (· ▷ (L.comparison p).app a)
    (Pseudofunctor.restrictFiberPullbackId_inv_as_app L.joint p a)).trans (id_whiskerRight _ _)

lemma pullbackIdHom_fiberFunctorIso_hom_app (p : Γ) (Y : L.jointFiber p) :
    (L.pullbackIdHom.fiberFunctorIso p).hom.app Y = 𝟙 ((L.fiberEquivalence p).functor.obj Y) :=
  (L.pullbackIdHom.fiberFunctorIso_hom_app p Y).trans
    (congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackIdHom_fiberIso_hom_as_app p ⟨SingleObj.star H⟩))

lemma pullbackIdHom_fiberFunctorIso_inv_app (p : Γ) (Y : L.jointFiber p) :
    (L.pullbackIdHom.fiberFunctorIso p).inv.app Y = 𝟙 ((L.fiberEquivalence p).functor.obj Y) :=
  (L.pullbackIdHom.fiberFunctorIso_inv_app p Y).trans
    (congrArg (fun m ↦ Cat.Hom₂.toNatTrans m |>.app Y)
      (L.pullbackIdHom_fiberIso_inv_as_app p ⟨SingleObj.star H⟩))

section Comp

variable {Λ : Type u₃} [Category.{v₃} Λ] {Δ : Type u₄} [Category.{v₄} Δ] (ψ : Λ ⥤ Γ) (χ : Δ ⥤ Λ)

/-- The morphism of lifts from the pullback of `L` along `ψ` and then along `χ` to the pullback
along `χ ⋙ ψ`. Its joint transformation and its fiber isomorphisms have identity components. -/
-- Exposed so that the joint transformation is definitionally `Pseudofunctor.pullbackCompInv`,
-- which the component lemmas below require.
@[expose] noncomputable def pullbackCompHom :
    ((L.pullback ψ).pullback χ).Hom (L.pullback (χ ⋙ ψ)) where
  joint := Pseudofunctor.pullbackCompInv (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H)))
    L.joint
  fiberIso l :=
    (associator (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}) _ _ _).symm ≪≫
      whiskerRightIso (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w})
        (L.joint.restrictFiberPullbackComp ψ χ l) (L.comparison (ψ.obj (χ.obj l))) ≪≫
      associator (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}) _ _ _

@[simp]
lemma pullbackCompHom_joint :
    (L.pullbackCompHom ψ χ).joint =
      Pseudofunctor.pullbackCompInv (χ.prod (𝟭 (SingleObj H))) (ψ.prod (𝟭 (SingleObj H)))
        L.joint :=
  (rfl)

lemma pullbackCompHom_fiberFunctorIso_hom_app (l : Δ) (Y : L.jointFiber (ψ.obj (χ.obj l))) :
    ((L.pullbackCompHom ψ χ).fiberFunctorIso l).hom.app Y =
      𝟙 ((L.fiberEquivalence (ψ.obj (χ.obj l))).functor.obj Y) := by
  refine ((L.pullbackCompHom ψ χ).fiberFunctorIso_hom_app l Y).trans ?_
  -- The associators of `Cat` have identity components.
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact (congrArg (fun m ↦ (L.fiberEquivalence (ψ.obj (χ.obj l))).functor.map
    (Cat.Hom₂.toNatTrans m |>.app Y))
      (L.joint.restrictFiberPullbackComp_hom_as_app ψ χ l ⟨SingleObj.star H⟩)).trans
        ((L.fiberEquivalence (ψ.obj (χ.obj l))).functor.map_id Y)

lemma pullbackCompHom_fiberFunctorIso_inv_app (l : Δ) (Y : L.jointFiber (ψ.obj (χ.obj l))) :
    ((L.pullbackCompHom ψ χ).fiberFunctorIso l).inv.app Y =
      𝟙 ((L.fiberEquivalence (ψ.obj (χ.obj l))).functor.obj Y) :=
  -- An isomorphism whose forward component is an identity has identity inverse component.
  (Iso.inv_eq_inv (((L.pullbackCompHom ψ χ).fiberFunctorIso l).app Y) (Iso.refl _)).mpr
    (L.pullbackCompHom_fiberFunctorIso_hom_app ψ χ l Y)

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
    ((L.mapActions φ hφ).pullback ψ).Hom
      ((L.pullback ψ).mapActions (fun l ↦ φ (ψ.obj l)) (fun l ↦ hφ (ψ.obj l))) :=
  .ofComparisonIso (L.pullback ψ).joint _ _ fun l ↦
    associator (B := LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w})
      (Pseudofunctor.restrictFiberPullback L.joint ψ l) (L.comparison (ψ.obj l)) (φ (ψ.obj l))

@[simp]
lemma mapActionsPullbackHom_joint :
    (L.mapActionsPullbackHom φ hφ ψ).joint = 𝟙 (L.pullback ψ).joint :=
  (rfl)

lemma mapActionsPullbackHom_fiberFunctorIso_hom_app (l : Λ) (Y : L.jointFiber (ψ.obj l)) :
    ((L.mapActionsPullbackHom φ hφ ψ).fiberFunctorIso l).hom.app Y =
      𝟙 (((φ (ψ.obj l)).app ⟨SingleObj.star H⟩).toFunctor.obj
        ((L.fiberEquivalence (ψ.obj l)).functor.obj Y)) :=
  Hom.ofComparisonIso_fiberFunctorIso_hom_app (L.pullback ψ).joint _ _ _ l Y

lemma mapActionsPullbackHom_fiberFunctorIso_inv_app (l : Λ) (Y : L.jointFiber (ψ.obj l)) :
    ((L.mapActionsPullbackHom φ hφ ψ).fiberFunctorIso l).inv.app Y =
      𝟙 (((φ (ψ.obj l)).app ⟨SingleObj.star H⟩).toFunctor.obj
        ((L.fiberEquivalence (ψ.obj l)).functor.obj Y)) :=
  Hom.ofComparisonIso_fiberFunctorIso_inv_app (L.pullback ψ).joint _ _ _ l Y

end MapActions

end TauCeti.EquivariantGroupoidLift
