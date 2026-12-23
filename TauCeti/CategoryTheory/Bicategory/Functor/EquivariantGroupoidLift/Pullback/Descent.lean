/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Comp
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.NatIso

import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Hom

/-!
# Descent of equivariant lifts along an equivalence

Let `e : Γ ≌ Λ` be an equivalence of categories and let `L : EquivariantGroupoidLift Γ actions` be
a coherent equivariant lift of a family of categorical actions of a monoid `H`. The descent of `L`
along `e` is the pullback `L.pullback e.inverse`, a lift along `Λ` of the actions
`actions (e.inverse l)`. This file shows that the descended lift determines `L`, and is determined
by it, up to equivalence of lifts.

* *Recovery.* Pulling the descent back along `e.functor` gives `L`. The pullback of the descent
  has prescribed actions `actions (e.inverse (e.functor p))`, not `actions p`; the transport of `L`
  along `e.unitInv.app p` is an equivariant equivalence between them, and after changing the
  prescribed actions along it there is a morphism of lifts to `L` (`pullbackInverseRecoverHom`).
* *Uniqueness.* Let `M` be any lift along `Λ` whose pullback along `e.functor` is identified with
  `L` by equivariant equivalences `χ p` of the prescribed actions. Then `M` is equivalent to the
  descent of `L`, after changing its prescribed actions along its own transport for the counit of
  `e` and along `χ` (`nonempty_equivalence_pullback_inverse`).

The change of prescribed actions cannot be omitted, even when all the actions involved are equal.
If `g : p ⟶ p'` is an arrow of `Γ` between different objects with `e.functor.map g` an identity,
then the transport functor along `g` of a pullback along `e.functor` is isomorphic to the identity,
whereas that of a general lift `L` may be any equivariant autoequivalence of the prescribed action.
A morphism of lifts identifies the transport functors, so such an `L` is not equivalent to a
pullback until its prescribed actions are changed.

Independence of the choice of `e.inverse`, including its compatibility with composition of the
comparisons between quasi-inverses, is the case of isomorphic functors `ψ ≅ ψ'` treated in
`TauCeti.EquivariantGroupoidLift.pullbackMapActionsHom` and
`TauCeti.EquivariantGroupoidLift.pullbackMapActionsCompIso`.

In the local geometric Langlands correspondence this applies to the groupoid of opers on the
punctured disc, with isomorphisms of the underlying local systems as morphisms: a family of
categories with loop group action over it descends to one over the groupoid of local systems.

## Main declarations

* `TauCeti.EquivariantGroupoidLift.pullbackInverseRecoverHom`: the morphism of lifts from the
  pullback of the descent to the original lift;
* `TauCeti.EquivariantGroupoidLift.nonempty_equivalence_pullback_inverse`: a lift whose pullback
  is `L` is equivalent to the descent of `L`.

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
  (L : EquivariantGroupoidLift Γ actions) (e : Γ ≌ Λ)

/-- The descent `L.pullback e.inverse` of `L` along an equivalence `e` recovers `L`: the morphism of
lifts to `L` from the pullback of the descent along `e.functor`, with its prescribed actions
`actions (e.inverse (e.functor p))` moved to `actions p` along the transport of `L` for the inverse
unit of `e`. It is an equivalence of lifts by `Hom.equivalence`. -/
-- Exposed so that the joint functors on fibers reduce to those of `L` along `e.unitInv`, as the
-- statements of the component lemmas below require.
@[expose] noncomputable def pullbackInverseRecoverHom :
    (((L.pullback e.inverse).pullback e.functor).mapActions
      (fun p ↦ L.normalizedTransport.transportStrongTrans (e.unitInv.app p))
      (fun _ ↦ inferInstance)).Hom L :=
  ((L.pullbackCompHom e.inverse e.functor).mapActions _ _).comp
    ((L.pullbackMapActionsHom e.unitIso.symm).comp L.pullbackIdHom)

@[simp]
lemma pullbackInverseRecoverHom_joint :
    (L.pullbackInverseRecoverHom e).joint =
      (L.pullbackCompHom e.inverse e.functor).joint ≫
        (L.pullbackMapActionsHom e.unitIso.symm).joint ≫ L.pullbackIdHom.joint :=
  (rfl)

/-- On prescribed fibers, the comparison of `L` with the pullback of its descent is the unit of the
fiber comparison of `L`, transported along the inverse unit of `e`. -/
lemma pullbackInverseRecoverHom_fiberFunctorIso_hom_app (p : Γ)
    (Y : L.jointFiber (e.inverse.obj (e.functor.obj p))) :
    ((L.pullbackInverseRecoverHom e).fiberFunctorIso p).hom.app Y =
      (L.fiberEquivalence p).functor.map ((L.jointMap (e.unitInv.app p)).map
        ((L.fiberEquivalence (e.inverse.obj (e.functor.obj p))).unit.app Y)) := by
  have h₁ := (((L.pullbackCompHom e.inverse e.functor).mapActions_fiberFunctorIso_hom_app
    (fun p ↦ L.normalizedTransport.transportStrongTrans (e.unitInv.app p))
      (fun _ ↦ inferInstance) p Y).trans
        (congrArg (L.transport (e.unitInv.app p)).map
          (L.pullbackCompHom_fiberFunctorIso_hom_app e.inverse e.functor p Y))).trans
            ((L.transport (e.unitInv.app p)).map_id _)
  have h₂ := (Hom.comp_fiberFunctorIso_hom_app (L.pullbackMapActionsHom e.unitIso.symm)
    L.pullbackIdHom p Y).trans ((congrArg₂ (· ≫ ·)
      (L.pullbackIdHom_fiberFunctorIso_hom_app p ((L.jointMap (e.unitInv.app p)).obj Y))
      (L.pullbackMapActionsHom_fiberFunctorIso_hom_app e.unitIso.symm p Y)).trans
        (Category.id_comp _))
  -- The fibers of the pullbacks are those of `L` only up to unfolding, so the components are
  -- combined by terms rather than by rewriting.
  exact (Hom.comp_fiberFunctorIso_hom_app ((L.pullbackCompHom e.inverse e.functor).mapActions _ _)
    ((L.pullbackMapActionsHom e.unitIso.symm).comp L.pullbackIdHom) p Y).trans
      ((congrArg₂ (· ≫ ·) h₂ h₁).trans (Category.comp_id _))

lemma pullbackInverseRecoverHom_fiberFunctorIso_inv_app (p : Γ)
    (Y : L.jointFiber (e.inverse.obj (e.functor.obj p))) :
    ((L.pullbackInverseRecoverHom e).fiberFunctorIso p).inv.app Y =
      (L.fiberEquivalence p).functor.map ((L.jointMap (e.unitInv.app p)).map
        ((L.fiberEquivalence (e.inverse.obj (e.functor.obj p))).unitInv.app Y)) :=
  (Iso.inv_eq_inv (((L.pullbackInverseRecoverHom e).fiberFunctorIso p).app Y)
    ((L.fiberEquivalence p).functor.mapIso ((L.jointMap (e.unitInv.app p)).mapIso
      ((L.fiberEquivalence (e.inverse.obj (e.functor.obj p))).unitIso.app Y)))).mpr
        (L.pullbackInverseRecoverHom_fiberFunctorIso_hom_app e p Y)

/-- Uniqueness of the descent. Let `M` be a lift along `Λ` whose pullback along `e.functor` maps to
`L` once its prescribed actions are identified with those of `L` by equivariant equivalences `χ p`.
Then `M` is equivalent to the descent `L.pullback e.inverse`, once its prescribed action at `l` is
moved to that at `e.functor (e.inverse l)` along the transport of `M` for the inverse counit of `e`,
and then to `actions (e.inverse l)` along `χ`. -/
theorem nonempty_equivalence_pullback_inverse
    {actionsΛ : Λ → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
    (M : EquivariantGroupoidLift Λ actionsΛ) (χ : ∀ p, actionsΛ (e.functor.obj p) ⟶ actions p)
    (hχ : ∀ p, ((χ p).app ⟨SingleObj.star H⟩).toFunctor.IsEquivalence)
    (f : ((M.pullback e.functor).mapActions χ hχ).Hom L) :
    Nonempty (Bicategory.Equivalence
      (M.mapActions
        (fun l ↦ M.normalizedTransport.transportStrongTrans (e.counitInv.app l) ≫
          χ (e.inverse.obj l))
        (fun l ↦ by have := hχ (e.inverse.obj l); infer_instance))
      (L.pullback e.inverse)) := by
  -- `M`, moved along its transport for the inverse counit, is its pullback along `e.functor` and
  -- then along `e.inverse`.
  let g : (M.mapActions (fun l ↦ M.normalizedTransport.transportStrongTrans (e.counitInv.app l))
      (fun _ ↦ inferInstance)).Hom ((M.pullback e.functor).pullback e.inverse) :=
    (Hom.mapActions _ _ M.pullbackIdHom.equivalence.inv).comp
      ((M.pullbackMapActionsHom e.counitIso.symm).comp
        (M.pullbackCompHom e.functor e.inverse).equivalence.inv)
  -- Changing the prescribed actions of both sides along `χ` and pulling `f` back gives the claim.
  exact ⟨((M.mapActionsCompHom _ _ _ _ _ _ (fun _ ↦ Iso.refl _)).equivalence.inv.comp
    ((Hom.mapActions _ _ g).comp
      (((M.pullback e.functor).mapActionsPullbackHom χ hχ e.inverse).equivalence.inv.comp
        (f.pullback e.inverse)))).equivalence⟩

end TauCeti.EquivariantGroupoidLift
