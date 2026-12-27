/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward.Basic

/-!
# The adjoint of the morphism `M~ ⟶ (Spec φ)_* N~`

Let `φ : R → S` be a ring map, `M` an `R`-module, `N` an `S`-module and `g : M → N` an `R`-linear
map. It induces a morphism `M~ ⟶ (Spec φ)_* N~` of sheaves of modules on `Spec R`
(`TauCeti.AlgebraicGeometry.tildeToPushforward`), and so, by the adjunction of pullback and
pushforward, a morphism `(Spec φ)^* M~ ⟶ N~` on `Spec S`. This file computes the latter: it is the
identification of `(Spec φ)^* M~` with `(S ⊗[R] M)~` followed by the morphism of sheaves associated
with the `S`-linear map `S ⊗[R] M → N`, `s ⊗ m ↦ s • g m`. In particular it is an isomorphism
exactly when that linear map is one, that is, when `g` exhibits `N` as the base change of `M`.

For a morphism `q : X ⟶ Spec R` from any scheme and any `𝒪_X`-module `P`, the morphisms
`q^* M~ ⟶ P` are the linear maps `Γ(X, ⊤) ⊗[R] M → Γ(P, ⊤)`
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeHomEquiv`). The statements here concern a morphism that
is given on the pushforward side, and express its adjoint through the identification of
`(Spec φ)^* M~` with the sheaf of a module on `Spec S`.

## Main statements

* `TauCeti.AlgebraicGeometry.homEquiv_symm_tildeToPushforward`: the adjoint
  `(Spec φ)^* M~ ⟶ N~` of the morphism induced by `g`.
* `TauCeti.AlgebraicGeometry.isIso_homEquiv_symm_tildeToPushforward_iff`: it is an isomorphism if
  and only if `S ⊗[R] M → N` is.

## References

* [The Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9) (pullback
  and pushforward of the sheaf of a module along a morphism of affine schemes)
* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2(d), (e).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R S : CommRingCat.{u}} (φ : R ⟶ S) {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}

/-- The linear map `M → Γ(Spec R, (Spec φ)_* N~) = Γ(Spec S, N~)` adjoint to the morphism
`M~ ⟶ (Spec φ)_* N~` induced by `g : M → N` is `g` followed by the map `N → Γ(Spec S, N~)`. -/
-- The objects of `map` are given so that `simp` can reassociate the composite.
@[reassoc (attr := simp)]
theorem
    tilde_adjunction_homEquiv_tildeToPushforward_comp_pushforwardCompModuleSpecΓFunctorIso_hom_app
    (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N) :
    (tilde.adjunction.homEquiv M _) (tildeToPushforward φ g) ≫
        (pushforwardCompModuleSpecΓFunctorIso φ).hom.app (tilde N) =
      g ≫ (ModuleCat.restrictScalars φ.hom).map (X := N) (Y := moduleSpecΓFunctor.obj (tilde N))
        (tilde.adjunction.unit.app N) := by
  -- The functor `M ↦ M~` sends `M` to `tilde M` by definition.
  let t : (tilde.functor R).obj M ⟶ (pushforward (Spec.map φ)).obj (tilde N) :=
    tildeToPushforward φ g
  refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
  -- The adjoint of a morphism from `M~` sends `m` to the image of its global section.
  have ht : tilde.adjunction.homEquiv M _ t m = t.app ⊤ (tilde.adjunction.unit.app M m) := by
    rw [Adjunction.homEquiv_unit, ConcreteCategory.comp_apply, moduleSpecΓFunctor_map_apply]
  have hr : (g ≫ (ModuleCat.restrictScalars φ.hom).map (tilde.adjunction.unit.app N)) m =
      tilde.adjunction.unit.app N (g m) := by
    rw [ConcreteCategory.comp_apply, ModuleCat.restrictScalars.map_apply]
  rw [tilde_adjunction_unit_app] at ht hr
  exact (ConcreteCategory.comp_apply _ _ m).trans
    ((pushforwardCompModuleSpecΓFunctorIso_hom_app_apply φ (tilde N) _).trans
      (ht.trans ((tildeToPushforward_toOpen φ g m).trans hr.symm)))

/-- **The adjoint of `M~ ⟶ (Spec φ)_* N~`.** For a ring map `φ : R → S` and an `R`-linear map `g`
from an `R`-module `M` to an `S`-module `N`, the morphism `(Spec φ)^* M~ ⟶ N~` adjoint to the
morphism `M~ ⟶ (Spec φ)_* N~` induced by `g` is the identification of `(Spec φ)^* M~` with
`(S ⊗[R] M)~` followed by the morphism associated with the linear map `S ⊗[R] M → N` adjoint to
`g`, which sends `s ⊗ m` to `s • g m`. -/
@[simp]
theorem homEquiv_symm_tildeToPushforward (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N) :
    ((pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _).symm (tildeToPushforward φ g) =
      (tildeFunctorCompPullbackIso φ).hom.app M ≫
        tilde.map (((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm g) := by
  let adjφ := pullbackPushforwardAdjunction (Spec.map φ)
  let adjE := ModuleCat.extendRestrictScalarsAdj φ.hom
  let g' := (adjE.homEquiv M N).symm g
  -- The functor `M ↦ M~` sends `M` to `tilde M` and a linear map `ψ` to `tilde.map ψ` by
  -- definition. This is also used for `N` and for `g'` below.
  let t : (tilde.functor R).obj M ⟶ (pushforward (Spec.map φ)).obj (tilde N) :=
    tildeToPushforward φ g
  -- The identification of `(Spec φ)^* M~` with `(S ⊗[R] M)~` is conjugate to the identification
  -- of the global sections of a pushforward, for the two composite adjunctions.
  have key := Adjunction.homEquiv_conjugateEquiv (tilde.adjunction.comp adjφ)
    (adjE.comp tilde.adjunction) (tildeFunctorCompPullbackIso φ).inv
    ((adjφ.homEquiv ((tilde.functor R).obj M) (tilde N)).symm t)
  rw [conjugateEquiv_tildeFunctorCompPullbackIso_inv] at key
  have hb : (tilde.adjunction.comp adjφ).homEquiv M (tilde N) ((adjφ.homEquiv _ _).symm t) =
      tilde.adjunction.homEquiv M _ t := by
    simp only [Adjunction.comp_homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hc : (adjE.comp tilde.adjunction).homEquiv M ((tilde.functor S).obj N)
      ((tilde.functor S).map g') =
        g ≫ (ModuleCat.restrictScalars φ.hom).map (tilde.adjunction.unit.app N) := by
    simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
    rw [tilde.adjunction.homEquiv_unit, Adjunction.unit_naturality,
      Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  rw [hb,
    tilde_adjunction_homEquiv_tildeToPushforward_comp_pushforwardCompModuleSpecΓFunctorIso_hom_app]
    at key
  -- The morphisms of `(tildeFunctorCompPullbackIso φ).app M` are the components at `M`, by
  -- definition of `Iso.app`.
  exact (Iso.inv_comp_eq ((tildeFunctorCompPullbackIso φ).app M)).1
    (((adjE.comp tilde.adjunction).homEquiv M (tilde N)).injective (key.symm.trans hc.symm))

/-- For a ring map `φ : R → S` and an `R`-linear map `g` from an `R`-module `M` to an `S`-module
`N`, the morphism `(Spec φ)^* M~ ⟶ N~` adjoint to the morphism `M~ ⟶ (Spec φ)_* N~` induced by `g`
is an isomorphism if and only if the linear map `S ⊗[R] M → N` adjoint to `g` is an isomorphism,
that is, if and only if `g` exhibits `N` as the base change of `M` to `S`. -/
-- Match the adjoint before `homEquiv_symm_tildeToPushforward` rewrites it.
@[simp↓]
theorem isIso_homEquiv_symm_tildeToPushforward_iff
    (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N) :
    IsIso (((pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _).symm
        (tildeToPushforward φ g)) ↔
      IsIso (((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm g) := by
  refine (iff_of_eq (congrArg IsIso (homEquiv_symm_tildeToPushforward φ g))).trans ?_
  -- The functor `M ↦ M~` is fully faithful, and sends a linear map `ψ` to `tilde.map ψ` by
  -- definition.
  let g' := ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm g
  exact (isIso_comp_left_iff ((tildeFunctorCompPullbackIso φ).hom.app M)
    ((tilde.functor S).map g')).trans (isIso_iff_of_reflects_iso g' (tilde.functor S))

end TauCeti.AlgebraicGeometry
