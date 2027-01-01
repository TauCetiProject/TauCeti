/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Module
public import TauCeti.Condensed.Discrete.Basic

/-!
# Free and discrete condensed `R`-modules

The free condensed `R`-module on the discrete condensed set on a set `Y` is the discrete
condensed module on the free `R`-module `Y →₀ R` (`TauCeti.locallyConstantCompFreeIso`). Both
functors are left adjoint to taking the underlying set of the sections over the point, so they
agree by uniqueness of left adjoints, compatibly with the units of the two adjunctions
(`TauCeti.unit_app_comp_map_locallyConstantCompFreeIso_hom_app`). The comparison of the two right
adjoints is `TauCeti.underlyingCompForgetIso`.

The unit at a module is the constant function on the point
(`ModuleCat.locallyConstantAdjunction_unit_app_apply`).

This file also provides the section comparison identifying sections of the locally constant
realization with locally constant functions (`ModuleCat.compHausLikeLocallyConstantSectionsEquiv`,
`ModuleCat.locallyConstantSectionsEquiv`, and `ModuleCat.locallyConstantSectionsEquiv_eq`),
together with the `Condensed.IsDiscrete` instance for
`(CondensedMod.LocallyConstant.functor R).obj M`.
-/

public section

universe u w

open CategoryTheory Functor Opposite

noncomputable section

open CondensedMod.LocallyConstant in
/-- The unit of the adjunction between the condensed modules of locally constant functions and the
sections over the point sends an element of `M` to the constant function on the point. -/
@[simp]
theorem ModuleCat.locallyConstantAdjunction_unit_app_apply {R : Type (u + 1)} [Ring R]
    (M : ModuleCat.{u + 1} R) (m : M) :
    dsimp% (CondensedMod.LocallyConstant.adjunction R).unit.app M m =
      (_root_.LocallyConstant.const _ m : _root_.LocallyConstant PUnit.{u + 1} M) := by
  have h : (CondensedMod.LocallyConstant.adjunction R).unit.app M =
      (functorIsoDiscreteAux₁ R M).hom := by
    rw [← Adjunction.homEquiv_id, CondensedMod.LocallyConstant.adjunction,
      Adjunction.homEquiv_ofNatIsoLeft_apply, Iso.symm_hom, Category.comp_id]
    -- By definition, the inverse of `functorIsoDiscrete` is `discrete` applied to
    -- `functorIsoDiscreteAux₁`, followed by the counit.
    have h' : (functorIsoDiscrete R).inv.app M =
        (Condensed.discrete _).map (functorIsoDiscreteAux₁ R M).hom ≫
          (Condensed.discreteUnderlyingAdj _).counit.app ((functor R).obj M) := rfl
    rw [h']
    let adj := Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)
    exact (congrArg (adj.homEquiv _ _) (adj.homEquiv_counit M ((functor R).obj M)
      (functorIsoDiscreteAux₁ R M).hom).symm).trans (Equiv.apply_symm_apply _ _)
  rw [h]
  -- `functorIsoDiscreteAux₁` is given by `LocallyConstant.constₗ`.
  rfl


end

namespace ModuleCat

/-- Sections of the locally constant realization on `CompHausLike P`, presented as locally
constant functions. -/
def compHausLikeLocallyConstantSectionsEquiv {P : TopCat.{u} → Prop}
    [CompHausLike.HasExplicitFiniteCoproducts.{0} P] [CompHausLike.HasExplicitPullbacks.{u} P]
    (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)
    {R : Type (max u w)} [Ring R] (M : ModuleCat.{max u w} R) (S : CompHausLike.{u} P) :
    have := CompHausLike.preregular hs
    ((CompHausLike.LocallyConstantModule.functor.{w, u} R hs).obj M).obj.obj (op S) ≃ₗ[R]
      LocallyConstant S M :=
  LinearEquiv.refl R _

/-- Restricting a locally constant section on `CompHausLike P` evaluates by precomposition. -/
@[simp]
theorem compHausLikeLocallyConstantSectionsEquiv_map_apply {P : TopCat.{u} → Prop}
    [CompHausLike.HasExplicitFiniteCoproducts.{0} P] [CompHausLike.HasExplicitPullbacks.{u} P]
    (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)
    {R : Type (max u w)} [Ring R] (M : ModuleCat.{max u w} R) {S T : CompHausLike.{u} P}
    (f : S ⟶ T)
    (s : have := CompHausLike.preregular hs
      ((CompHausLike.LocallyConstantModule.functor.{w, u} R hs).obj M).obj.obj (op T))
    (x : S) :
    compHausLikeLocallyConstantSectionsEquiv hs M S
        (((CompHausLike.LocallyConstantModule.functor.{w, u} R hs).obj M).obj.map f.op s) x =
      compHausLikeLocallyConstantSectionsEquiv hs M T s (f x) :=
  CompHausLike.LocallyConstantModule.functor_obj_obj_map_hom_apply_apply R hs M f.op s x

/-- A coefficient-module map acts pointwise under `compHausLikeLocallyConstantSectionsEquiv`. -/
@[simp]
theorem compHausLikeLocallyConstantSectionsEquiv_map_app_apply {P : TopCat.{u} → Prop}
    [CompHausLike.HasExplicitFiniteCoproducts.{0} P] [CompHausLike.HasExplicitPullbacks.{u} P]
    (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)
    {R : Type (max u w)} [Ring R] {M N : ModuleCat.{max u w} R} (f : M ⟶ N)
    (S : CompHausLike.{u} P)
    (s : have := CompHausLike.preregular hs
      ((CompHausLike.LocallyConstantModule.functor.{w, u} R hs).obj M).obj.obj (op S))
    (x : S) :
    compHausLikeLocallyConstantSectionsEquiv hs N S
        (((CompHausLike.LocallyConstantModule.functor.{w, u} R hs).map f).hom.app (op S) s) x =
      f (compHausLikeLocallyConstantSectionsEquiv hs M S s x) :=
  CompHausLike.LocallyConstantModule.functor_map_hom_app_hom_apply_apply R hs f (op S) s x

/-- Sections of the condensed locally constant realization, presented as locally constant
functions. -/
def locallyConstantSectionsEquiv {R : Type (u + 1)} [Ring R] (M : ModuleCat.{u + 1} R)
    (S : CompHaus.{u}) :
    ((CondensedMod.LocallyConstant.functor R).obj M).obj.obj (op S) ≃ₗ[R] LocallyConstant S M :=
  compHausLikeLocallyConstantSectionsEquiv _ M S

/-- `locallyConstantSectionsEquiv` is the `CompHaus` case of
`compHausLikeLocallyConstantSectionsEquiv`. -/
theorem locallyConstantSectionsEquiv_eq {R : Type (u + 1)} [Ring R] (M : ModuleCat.{u + 1} R)
    (S : CompHaus.{u}) :
    locallyConstantSectionsEquiv M S = compHausLikeLocallyConstantSectionsEquiv _ M S :=
  (rfl)

/-- Restricting a locally constant condensed section evaluates by precomposition. -/
@[simp]
theorem locallyConstantSectionsEquiv_map_apply {R : Type (u + 1)} [Ring R]
    (M : ModuleCat.{u + 1} R) {S T : CompHaus.{u}} (f : S ⟶ T)
    (s : ((CondensedMod.LocallyConstant.functor R).obj M).obj.obj (op T)) (x : S) :
    locallyConstantSectionsEquiv M S
        (((CondensedMod.LocallyConstant.functor R).obj M).obj.map f.op s) x =
      locallyConstantSectionsEquiv M T s (f x) :=
  compHausLikeLocallyConstantSectionsEquiv_map_apply _ M f s x

/-- A coefficient-module map acts pointwise under `locallyConstantSectionsEquiv`. -/
@[simp]
theorem locallyConstantSectionsEquiv_map_app_apply {R : Type (u + 1)} [Ring R]
    {M N : ModuleCat.{u + 1} R} (f : M ⟶ N) (S : CompHaus.{u})
    (s : ((CondensedMod.LocallyConstant.functor R).obj M).obj.obj (op S)) (x : S) :
    locallyConstantSectionsEquiv N S
        (((CondensedMod.LocallyConstant.functor R).map f).hom.app (op S) s) x =
      f (locallyConstantSectionsEquiv M S s x) :=
  compHausLikeLocallyConstantSectionsEquiv_map_app_apply _ f S s x

end ModuleCat

namespace CondensedMod

/-- The condensed module of locally constant functions to an `R`-module `M` is discrete. -/
instance isDiscrete_locallyConstant {R : Type (u + 1)} [Ring R] (M : ModuleCat.{u + 1} R) :
    Condensed.IsDiscrete ((CondensedMod.LocallyConstant.functor R).obj M) :=
  Sheaf.isConstant_of_iso _ ((CondensedMod.LocallyConstant.functorIsoDiscrete R).app M)

end CondensedMod

noncomputable section

namespace TauCeti

open Condensed

variable (R : Type (u + 1)) [Ring R]

/-- Taking the sections over the point of a condensed `R`-module and then its underlying set is
the same as forgetting the module structure first and then taking the sections over the point:
the forgetful functor from condensed modules to condensed sets acts sectionwise, so both functors
send `M` to the underlying set of `M(*)`. -/
def underlyingCompForgetIso :
    underlying (ModuleCat R) ⋙ CategoryTheory.forget (ModuleCat R) ≅
      Condensed.forget R ⋙ (sheafSections (coherentTopology CompHaus.{u}) (Type (u + 1))).obj
        (Opposite.op (CompHaus.of PUnit.{u + 1})) :=
  Iso.refl _

/-- The components of `underlyingCompForgetIso` are identities. -/
@[simp]
lemma underlyingCompForgetIso_hom_app (M : CondensedMod.{u} R) :
    (underlyingCompForgetIso R).hom.app M = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `underlyingCompForgetIso` are identities. -/
@[simp]
lemma underlyingCompForgetIso_inv_app (M : CondensedMod.{u} R) :
    (underlyingCompForgetIso R).inv.app M = 𝟙 _ :=
  (rfl)

/-- The free condensed `R`-module on a discrete condensed set is the discrete condensed module on
the free `R`-module, by uniqueness of left adjoints. -/
def locallyConstantCompFreeIso :
    CondensedSet.LocallyConstant.functor.{u} ⋙ free R ≅
      ModuleCat.free R ⋙ CondensedMod.LocallyConstant.functor R :=
  ((CompHausLike.LocallyConstant.adjunction _ _).comp (freeForgetAdjunction R)).leftAdjointUniq
    (((ModuleCat.adj R).comp (CondensedMod.LocallyConstant.adjunction R)).ofNatIsoRight
      (underlyingCompForgetIso R))

/-- `locallyConstantCompFreeIso` is compatible with the units of the two adjunctions it compares:
the unit of `CondensedSet.LocallyConstant.functor ⋙ free R`, followed by the underlying map of
`locallyConstantCompFreeIso`, is the unit of
`ModuleCat.free R ⋙ CondensedMod.LocallyConstant.functor R`. -/
@[reassoc]
theorem unit_app_comp_map_locallyConstantCompFreeIso_hom_app (X : Type (u + 1)) :
    ((CompHausLike.LocallyConstant.adjunction.{u, u + 1} _ _).comp
        (freeForgetAdjunction R)).unit.app X ≫
      (Condensed.forget R ⋙ (sheafSections _ _).obj _).map
        ((locallyConstantCompFreeIso R).hom.app X) =
    ((ModuleCat.adj R).comp (CondensedMod.LocallyConstant.adjunction R)).unit.app X := by
  refine (Adjunction.unit_leftAdjointUniq_hom_app _ _ X).trans ?_
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]
  exact Category.comp_id _

end TauCeti
