/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.EquivariantTransport
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Linear
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Comp
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Hom
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.NatIso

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
  prescribed actions along it there is a morphism of lifts to `L` (`pullbackInverseFunctorHom`).
* *Uniqueness.* Let `M` be any lift along `Λ` whose pullback along `e.functor` is identified with
  `L` by equivariant equivalences `χ p` of the prescribed actions. Then `M` is equivalent to the
  descent of `L`, after changing its prescribed actions along its own transport for the counit of
  `e` and along `χ` (`pullbackInverseHomOfHom`, `nonempty_equivalence_pullback_inverse`).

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

* `TauCeti.EquivariantGroupoidLift.pullbackInverseFunctorHom`: the morphism of lifts from the
  pullback of the descent to the original lift;
* `TauCeti.EquivariantGroupoidLift.pullbackInverseFiberEquivalence`: the equivariant equivalence of
  the fiber of the descent at `l` with `actions p`, for `e.functor.obj p ≅ l`, and
  `TauCeti.EquivariantGroupoidLift.pullbackInverseFiberEquivalenceTransportIso`, its compatibility
  with transport;
* `TauCeti.EquivariantGroupoidLift.pullbackFunctorInverseHom`: the morphism of lifts from a lift
  along `Λ` to its pullback along `e.functor` and then along `e.inverse`;
* `TauCeti.EquivariantGroupoidLift.pullbackInverseHomOfHom`: the morphism of lifts to the descent
  of `L` from a lift whose pullback is `L`;
* `TauCeti.EquivariantGroupoidLift.nonempty_equivalence_pullback_inverse`: a lift whose pullback
  is `L` is equivalent to the descent of `L`;
* `TauCeti.EquivariantGroupoidLift.exists_isLinear_iff_of_equivalence`: existence of a scalar-linear
  lift along `Γ`, in terms of scalar-linear lifts along `Λ`.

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
@[expose] noncomputable def pullbackInverseFunctorHom :
    (((L.pullback e.inverse).pullback e.functor).mapActions
      (fun p ↦ L.normalizedTransport.transportStrongTrans (e.unitInv.app p))
      (fun _ ↦ inferInstance)).Hom L :=
  ((L.pullbackCompInv e.inverse e.functor).mapActions _ _).comp
    ((L.pullbackMapActionsHom e.unitIso.symm).comp L.pullbackIdHom)

@[simp]
lemma pullbackInverseFunctorHom_joint :
    (L.pullbackInverseFunctorHom e).joint =
      (L.pullbackCompInv e.inverse e.functor).joint ≫
        (L.pullbackMapActionsHom e.unitIso.symm).joint ≫ L.pullbackIdHom.joint :=
  (rfl)

/-- On prescribed fibers, the comparison of `L` with the pullback of its descent is the unit of the
fiber comparison of `L`, transported along the inverse unit of `e`. -/
lemma pullbackInverseFunctorHom_fiberFunctorIso_hom_app (p : Γ)
    (Y : L.jointFiber (e.inverse.obj (e.functor.obj p))) :
    ((L.pullbackInverseFunctorHom e).fiberFunctorIso p).hom.app Y =
      (L.fiberEquivalence p).functor.map ((L.jointMap (e.unitInv.app p)).map
        ((L.fiberEquivalence (e.inverse.obj (e.functor.obj p))).unit.app Y)) := by
  have h₁ := (((L.pullbackCompInv e.inverse e.functor).mapActions_fiberFunctorIso_hom_app
    (fun p ↦ L.normalizedTransport.transportStrongTrans (e.unitInv.app p))
      (fun _ ↦ inferInstance) p Y).trans
        (congrArg (L.transport (e.unitInv.app p)).map
          (L.pullbackCompInv_fiberFunctorIso_hom_app e.inverse e.functor p Y))).trans
            ((L.transport (e.unitInv.app p)).map_id _)
  have h₂ := (Hom.comp_fiberFunctorIso_hom_app (L.pullbackMapActionsHom e.unitIso.symm)
    L.pullbackIdHom p Y).trans ((congrArg₂ (· ≫ ·)
      (L.pullbackIdHom_fiberFunctorIso_hom_app p ((L.jointMap (e.unitInv.app p)).obj Y))
      (L.pullbackMapActionsHom_fiberFunctorIso_hom_app e.unitIso.symm p Y)).trans
        (Category.id_comp _))
  -- The fibers of the pullbacks are those of `L` only up to unfolding, so the components are
  -- combined by terms rather than by rewriting.
  exact (Hom.comp_fiberFunctorIso_hom_app ((L.pullbackCompInv e.inverse e.functor).mapActions _ _)
    ((L.pullbackMapActionsHom e.unitIso.symm).comp L.pullbackIdHom) p Y).trans
      ((congrArg₂ (· ≫ ·) h₂ h₁).trans (Category.comp_id _))

lemma pullbackInverseFunctorHom_fiberFunctorIso_inv_app (p : Γ)
    (Y : L.jointFiber (e.inverse.obj (e.functor.obj p))) :
    ((L.pullbackInverseFunctorHom e).fiberFunctorIso p).inv.app Y =
      (L.fiberEquivalence p).functor.map ((L.jointMap (e.unitInv.app p)).map
        ((L.fiberEquivalence (e.inverse.obj (e.functor.obj p))).unitInv.app Y)) :=
  -- By definition, the inverses of the two isomorphisms below are the two sides of this lemma, and
  -- their morphisms are those of the lemma for `hom`; the endpoints agree up to unfolding the
  -- pullbacks.
  (Iso.inv_eq_inv (((L.pullbackInverseFunctorHom e).fiberFunctorIso p).app Y)
    ((L.fiberEquivalence p).functor.mapIso ((L.jointMap (e.unitInv.app p)).mapIso
      ((L.fiberEquivalence (e.inverse.obj (e.functor.obj p))).unitIso.app Y)))).mpr
        (L.pullbackInverseFunctorHom_fiberFunctorIso_hom_app e p Y)

/-! ### The fibers of the descent -/

/-- **Fibers of the descent.** An isomorphism `f : e.functor.obj p ≅ l` identifies the prescribed
action `actions (e.inverse l)` of the descent at `l` with the action `actions p`, by an equivariant
equivalence: the transport of `L` along the isomorphism `e.inverse l ≅ p` corresponding to `f`. -/
noncomputable def pullbackInverseFiberEquivalence {p : Γ} {l : Λ} (f : e.functor.obj p ≅ l) :
    Bicategory.Equivalence (actions (e.inverse.obj l)) (actions p) :=
  L.normalizedTransport.equivariantTransportEquivalence
    (e.inverse.mapIso f.symm ≪≫ (e.unitIso.app p).symm)

@[simp]
lemma pullbackInverseFiberEquivalence_hom {p : Γ} {l : Λ} (f : e.functor.obj p ≅ l) :
    (L.pullbackInverseFiberEquivalence e f).hom =
      L.normalizedTransport.transportStrongTrans (e.inverse.map f.inv ≫ e.unitInv.app p) :=
  (rfl)

@[simp]
lemma pullbackInverseFiberEquivalence_inv {p : Γ} {l : Λ} (f : e.functor.obj p ≅ l) :
    (L.pullbackInverseFiberEquivalence e f).inv =
      L.normalizedTransport.transportStrongTrans (e.unit.app p ≫ e.inverse.map f.hom) :=
  (rfl)

/-- The identifications of the fibers of the descent commute with transport. Let `h : p ⟶ p'` and
`g : l ⟶ l'` correspond to each other under `f : e.functor.obj p ≅ l` and
`f' : e.functor.obj p' ≅ l'`. Then the transport of the descent along `g`, which is that of `L`
along `e.inverse.map g`, corresponds to the transport of `L` along `h`, by an invertible
modification. -/
noncomputable def pullbackInverseFiberEquivalenceTransportIso {p p' : Γ} {l l' : Λ}
    (f : e.functor.obj p ≅ l) (f' : e.functor.obj p' ≅ l') (h : p ⟶ p') (g : l ⟶ l')
    (w : f.hom ≫ g = e.functor.map h ≫ f'.hom) :
    L.normalizedTransport.transportStrongTrans (e.inverse.map g) ≫
        (L.pullbackInverseFiberEquivalence e f').hom ≅
      (L.pullbackInverseFiberEquivalence e f).hom ≫
        L.normalizedTransport.transportStrongTrans h :=
  (L.normalizedTransport.transportStrongTransComp (e.inverse.map g)
      (e.inverse.map f'.inv ≫ e.unitInv.app p') _ rfl).symm ≪≫
    L.normalizedTransport.transportStrongTransComp
      (e.inverse.map f.inv ≫ e.unitInv.app p) h _ (by
        obtain rfl : g = f.inv ≫ e.functor.map h ≫ f'.hom := by rw [← w, Iso.inv_hom_id_assoc]
        simp)

/-! ### Uniqueness -/

section Unique

variable {actionsΛ : Λ → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
  (M : EquivariantGroupoidLift Λ actionsΛ)

/-- The morphism of lifts from `M`, with its prescribed action at `l` moved to that at
`e.functor (e.inverse l)` along the transport of `M` for the inverse counit of `e`, to the pullback
of `M` along `e.functor` and then along `e.inverse`. -/
-- Exposed so that the joint functors on fibers reduce to those of `M` along `e.counitInv`, as the
-- statements of the component lemmas below require.
@[expose] noncomputable def pullbackFunctorInverseHom :
    (M.mapActions (fun l ↦ M.normalizedTransport.transportStrongTrans (e.counitInv.app l))
      (fun _ ↦ inferInstance)).Hom ((M.pullback e.functor).pullback e.inverse) :=
  (M.pullbackIdInv.mapActions _ _).comp
    ((M.pullbackMapActionsHom e.counitIso.symm).comp (M.pullbackCompHom e.functor e.inverse))

@[simp]
lemma pullbackFunctorInverseHom_joint :
    (M.pullbackFunctorInverseHom e).joint =
      M.pullbackIdInv.joint ≫ (M.pullbackMapActionsHom e.counitIso.symm).joint ≫
        (M.pullbackCompHom e.functor e.inverse).joint :=
  (rfl)

/-- On prescribed fibers, the comparison of `M` with its iterated pullback is the unit of the fiber
comparison of `M`, transported along the inverse counit of `e`. -/
lemma pullbackFunctorInverseHom_fiberFunctorIso_hom_app (l : Λ) (Y : M.jointFiber l) :
    ((M.pullbackFunctorInverseHom e).fiberFunctorIso l).hom.app Y =
      (M.fiberEquivalence (e.functor.obj (e.inverse.obj l))).functor.map
        ((M.jointMap (e.counitInv.app l)).map ((M.fiberEquivalence l).unit.app Y)) := by
  have h₁ := ((M.pullbackIdInv.mapActions_fiberFunctorIso_hom_app
    (fun l ↦ M.normalizedTransport.transportStrongTrans (e.counitInv.app l))
      (fun _ ↦ inferInstance) l Y).trans (congrArg (M.transport (e.counitInv.app l)).map
        (M.pullbackIdInv_fiberFunctorIso_hom_app l Y))).trans
          ((M.transport (e.counitInv.app l)).map_id _)
  have h₂ := (Hom.comp_fiberFunctorIso_hom_app (M.pullbackMapActionsHom e.counitIso.symm)
    (M.pullbackCompHom e.functor e.inverse) l Y).trans ((congrArg₂ (· ≫ ·)
      (M.pullbackCompHom_fiberFunctorIso_hom_app e.functor e.inverse l
        ((M.jointMap (e.counitInv.app l)).obj Y))
      (M.pullbackMapActionsHom_fiberFunctorIso_hom_app e.counitIso.symm l Y)).trans
        (Category.id_comp _))
  -- As in `pullbackInverseFunctorHom_fiberFunctorIso_hom_app`, the components are combined by
  -- terms.
  exact (Hom.comp_fiberFunctorIso_hom_app (M.pullbackIdInv.mapActions _ _)
    ((M.pullbackMapActionsHom e.counitIso.symm).comp
      (M.pullbackCompHom e.functor e.inverse)) l Y).trans
        ((congrArg₂ (· ≫ ·) h₂ h₁).trans (Category.comp_id _))

lemma pullbackFunctorInverseHom_fiberFunctorIso_inv_app (l : Λ) (Y : M.jointFiber l) :
    ((M.pullbackFunctorInverseHom e).fiberFunctorIso l).inv.app Y =
      (M.fiberEquivalence (e.functor.obj (e.inverse.obj l))).functor.map
        ((M.jointMap (e.counitInv.app l)).map ((M.fiberEquivalence l).unitInv.app Y)) :=
  -- As for `pullbackInverseFunctorHom_fiberFunctorIso_inv_app`.
  (Iso.inv_eq_inv (((M.pullbackFunctorInverseHom e).fiberFunctorIso l).app Y)
    ((M.fiberEquivalence (e.functor.obj (e.inverse.obj l))).functor.mapIso
      ((M.jointMap (e.counitInv.app l)).mapIso ((M.fiberEquivalence l).unitIso.app Y)))).mpr
        (M.pullbackFunctorInverseHom_fiberFunctorIso_hom_app e l Y)

variable (χ : ∀ p, actionsΛ (e.functor.obj p) ⟶ actions p)
  (hχ : ∀ p, ((χ p).app ⟨SingleObj.star H⟩).toFunctor.IsEquivalence)
  (f : ((M.pullback e.functor).mapActions χ hχ).Hom L)

/-- The comparison with the descent induced by a morphism of lifts `f` to `L`. Let `M` be a lift
along `Λ` whose pullback along `e.functor` maps to `L` by `f`, once its prescribed actions are
identified with those of `L` by equivariant equivalences `χ p`. This is the morphism of lifts to the
descent `L.pullback e.inverse` from `M`, with its prescribed action at `l` moved to that at
`e.functor (e.inverse l)` along the transport of `M` for the inverse counit of `e`, and then to
`actions (e.inverse l)` along `χ`. It is an equivalence of lifts by `Hom.equivalence`. -/
-- Exposed so that the joint functors on fibers reduce to those of `M` along `e.counitInv` followed
-- by those of `f`, as the statements of the component lemmas below require.
@[expose] noncomputable def pullbackInverseHomOfHom :
    ((M.mapActions (fun l ↦ M.normalizedTransport.transportStrongTrans (e.counitInv.app l))
      (fun _ ↦ inferInstance)).mapActions (fun l ↦ χ (e.inverse.obj l))
        (fun l ↦ hχ (e.inverse.obj l))).Hom (L.pullback e.inverse) :=
  ((M.pullbackFunctorInverseHom e).mapActions _ _).comp
    (((M.pullback e.functor).mapActionsPullbackHom χ hχ e.inverse).comp (f.pullback e.inverse))

@[simp]
lemma pullbackInverseHomOfHom_joint :
    (L.pullbackInverseHomOfHom e M χ hχ f).joint =
      (M.pullbackFunctorInverseHom e).joint ≫
        𝟙 ((M.pullback e.functor).pullback e.inverse).joint ≫ (f.pullback e.inverse).joint :=
  (rfl)

/-- On prescribed fibers, the comparison of `M` with the descent of `L` is that of `f`, followed by
the image under `χ` of the unit of the fiber comparison of `M`, transported along the inverse counit
of `e`. -/
lemma pullbackInverseHomOfHom_fiberFunctorIso_hom_app (l : Λ) (Y : M.jointFiber l) :
    ((L.pullbackInverseHomOfHom e M χ hχ f).fiberFunctorIso l).hom.app Y =
      (f.fiberFunctorIso (e.inverse.obj l)).hom.app
          ((M.jointMap (e.counitInv.app l)).obj Y) ≫
        ((χ (e.inverse.obj l)).app ⟨SingleObj.star H⟩).toFunctor.map
          ((M.fiberEquivalence (e.functor.obj (e.inverse.obj l))).functor.map
            ((M.jointMap (e.counitInv.app l)).map ((M.fiberEquivalence l).unit.app Y))) := by
  let Z := (M.jointMap (e.counitInv.app l)).obj Y
  have h₁ := ((M.pullbackFunctorInverseHom e).mapActions_fiberFunctorIso_hom_app
    (fun l ↦ χ (e.inverse.obj l)) (fun l ↦ hχ (e.inverse.obj l)) l Y).trans
      (congrArg ((χ (e.inverse.obj l)).app ⟨SingleObj.star H⟩).toFunctor.map
        (M.pullbackFunctorInverseHom_fiberFunctorIso_hom_app e l Y))
  have h₂ := (Hom.comp_fiberFunctorIso_hom_app
    ((M.pullback e.functor).mapActionsPullbackHom χ hχ e.inverse) (f.pullback e.inverse) l Z).trans
      ((congrArg₂ (· ≫ ·) (f.pullback_fiberFunctorIso_hom_app e.inverse l Z)
        ((M.pullback e.functor).mapActionsPullbackHom_fiberFunctorIso_hom_app
          χ hχ e.inverse l Z)).trans (Category.comp_id _))
  -- As in `pullbackInverseFunctorHom_fiberFunctorIso_hom_app`, the components are combined by
  -- terms, since the fibers of the pullbacks are those of `M` only up to unfolding.
  exact (Hom.comp_fiberFunctorIso_hom_app ((M.pullbackFunctorInverseHom e).mapActions _ _)
    (((M.pullback e.functor).mapActionsPullbackHom χ hχ e.inverse).comp (f.pullback e.inverse))
      l Y).trans (congrArg₂ (· ≫ ·) h₂ h₁)

lemma pullbackInverseHomOfHom_fiberFunctorIso_inv_app (l : Λ) (Y : M.jointFiber l) :
    ((L.pullbackInverseHomOfHom e M χ hχ f).fiberFunctorIso l).inv.app Y =
      ((χ (e.inverse.obj l)).app ⟨SingleObj.star H⟩).toFunctor.map
          ((M.fiberEquivalence (e.functor.obj (e.inverse.obj l))).functor.map
            ((M.jointMap (e.counitInv.app l)).map ((M.fiberEquivalence l).unitInv.app Y))) ≫
        (f.fiberFunctorIso (e.inverse.obj l)).inv.app
          ((M.jointMap (e.counitInv.app l)).obj Y) :=
  -- As for `pullbackInverseFunctorHom_fiberFunctorIso_inv_app`.
  (Iso.inv_eq_inv (((L.pullbackInverseHomOfHom e M χ hχ f).fiberFunctorIso l).app Y)
    ((f.fiberFunctorIso (e.inverse.obj l)).app ((M.jointMap (e.counitInv.app l)).obj Y) ≪≫
      ((χ (e.inverse.obj l)).app ⟨SingleObj.star H⟩).toFunctor.mapIso
        ((M.fiberEquivalence (e.functor.obj (e.inverse.obj l))).functor.mapIso
          ((M.jointMap (e.counitInv.app l)).mapIso
            ((M.fiberEquivalence l).unitIso.app Y))))).mpr
              (L.pullbackInverseHomOfHom_fiberFunctorIso_hom_app e M χ hχ f l Y)

/-- The descent is unique up to equivalence of lifts: a lift `M` along `Λ` whose pullback along
`e.functor` maps to `L` is equivalent to `L.pullback e.inverse`, after the change of prescribed
actions in `pullbackInverseHomOfHom`. -/
theorem nonempty_equivalence_pullback_inverse
    (f : ((M.pullback e.functor).mapActions χ hχ).Hom L) :
    Nonempty (Bicategory.Equivalence
      ((M.mapActions (fun l ↦ M.normalizedTransport.transportStrongTrans (e.counitInv.app l))
        (fun _ ↦ inferInstance)).mapActions (fun l ↦ χ (e.inverse.obj l))
          (fun l ↦ hχ (e.inverse.obj l)))
      (L.pullback e.inverse)) :=
  ⟨(L.pullbackInverseHomOfHom e M χ hχ f).equivalence⟩

end Unique

/-! ### Scalar-linear lifts -/

section Linear

variable (actions) (R : Type*) [Semiring R]
  [∀ p, Preadditive (fiber actions p)] [∀ p, CategoryTheory.Linear R (fiber actions p)]

/-- **Scalar-linear lifts along equivalent categories.** For an equivalence `e : Γ ≌ Λ`, the actions
`actions` have a scalar-linear lift along `Γ` exactly when there is a scalar-linear lift `M` along
`Λ` of the actions at the objects `e.inverse l`, together with scalar-linear equivariant
equivalences from the action of `M` at the image of `p` to `actions p`, for every `p`. No
compatibility between the equivalences at different `p` is asked for. -/
theorem exists_isLinear_iff_of_equivalence :
    (∃ L : EquivariantGroupoidLift Γ actions, L.IsLinear R) ↔
      ∃ (M : EquivariantGroupoidLift Λ fun l ↦ actions (e.inverse.obj l))
        (φ : ∀ p, actions (e.inverse.obj (e.functor.obj p)) ⟶ actions p),
        M.IsLinear R ∧ ∀ p, ((φ p).app ⟨SingleObj.star H⟩).toFunctor.IsEquivalence ∧
          -- The explicit fiber types keep instance search on the prescribed scalar structures.
          Functor.Linear R (show fiber actions (e.inverse.obj (e.functor.obj p)) ⥤ fiber actions p
            from ((φ p).app ⟨SingleObj.star H⟩).toFunctor) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.pullback e.inverse,
      fun p ↦ L.normalizedTransport.transportStrongTrans (e.unitInv.app p),
      isLinear_pullback R L e.inverse, fun p ↦ ⟨inferInstance, by
        rw [NormalizedTransport.transportStrongTrans_app, Functor.toCatHom_toFunctor]
        exact hL.linear_transport _⟩⟩
  · rintro ⟨M, φ, hM, hφ⟩
    have (p : Γ) := (hφ p).2
    exact ⟨(M.pullback e.functor).mapActions φ fun p ↦ (hφ p).1,
      ((M.pullback e.functor).isLinear_mapActions_iff R φ _).2 (isLinear_pullback R M e.functor)⟩

end Linear

end TauCeti.EquivariantGroupoidLift
