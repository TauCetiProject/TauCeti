/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Module

/-!
# Free condensed modules on discrete condensed sets

The free condensed `R`-module on the discrete condensed set on a set `Y` is the discrete
condensed module on the free `R`-module `Y →₀ R` (`TauCeti.locallyConstantCompFreeIso`). Both
functors are left adjoint to taking the underlying set of the sections over the point, so they
agree by uniqueness of left adjoints, compatibly with the units of the two adjunctions
(`TauCeti.unit_app_comp_map_locallyConstantCompFreeIso_hom_app`). The comparison of the two right
adjoints is `TauCeti.underlyingCompForgetIso`.

The unit of the adjunction between modules and condensed modules which defines the discrete
condensed module of locally constant functions sends an element to the constant function
(`CondensedMod.LocallyConstant.adjunction_unit_app_apply`).
-/

public section

universe u

open CategoryTheory Functor

noncomputable section

/-- The unit of the adjunction between the condensed modules of locally constant functions and the
sections over the point sends an element of `M` to the constant function on the point. -/
theorem CondensedMod.LocallyConstant.adjunction_unit_app_apply {R : Type (u + 1)} [Ring R]
    (M : ModuleCat.{u + 1} R) (m : M) :
    (CondensedMod.LocallyConstant.adjunction R).unit.app M m =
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
    let adj := Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)
    have h'' (N : CondensedMod.{u} R) : adj.homEquiv _ _ (adj.counit.app N) = 𝟙 _ :=
      (Equiv.eq_symm_apply _).1 (adj.homEquiv_symm_id N).symm
    rw [h']
    exact (adj.homEquiv_naturality_left (functorIsoDiscreteAux₁ R M).hom
      (adj.counit.app ((functor R).obj M))).trans
        ((congrArg _ (h'' _)).trans (Category.comp_id _))
  rw [h]
  -- `functorIsoDiscreteAux₁` is given by `LocallyConstant.constₗ`.
  rfl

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
