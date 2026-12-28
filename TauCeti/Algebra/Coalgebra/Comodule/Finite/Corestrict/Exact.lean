/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Linearity and exactness of corestriction of finite comodules

Corestriction of finitely generated right comodules along a coalgebra morphism `f : C → D`
(`TauCeti.FGComoduleCat.corestrict`) leaves the underlying modules and linear maps unchanged:
followed by the forgetful functor to modules it is the forgetful functor
(`TauCeti.FGComoduleCat.corestrictCompForget₂Iso`). Over a Noetherian ring with flat coalgebras,
finite comodules form abelian categories whose forgetful functors are exact and faithful, hence
reflect finite limits and colimits; so corestriction preserves finite limits and finite colimits.
In particular corestriction of finite-dimensional comodules over a field is exact.

The restriction of corestriction to finite projective comodules
(`CoalgHom.corestrictProjective`) is additive and linear too.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v w x

namespace FGComoduleCat

variable {R : Type u} [CommRing R]
variable {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Corestriction preserves addition of comodule morphisms. -/
instance (f : C →ₗc[R] D) : (corestrict.{u, v, w, x} f).Additive where
  map_add := rfl

/-- Corestriction is linear over the base ring. -/
instance (f : C →ₗc[R] D) : (corestrict.{u, v, w, x} f).Linear R where
  map_smul _ _ := rfl

/-- Corestriction of finite projective comodules preserves addition of comodule morphisms. -/
instance (f : C →ₗc[R] D) : (CoalgHom.corestrictProjective.{u, v, w, x} f).Additive :=
  inferInstanceAs ((isProjective R D).lift ((isProjective R C).ι ⋙ corestrict f) _).Additive

/-- Corestriction of finite projective comodules is linear over the base ring. -/
instance (f : C →ₗc[R] D) : (CoalgHom.corestrictProjective.{u, v, w, x} f).Linear R :=
  inferInstanceAs (((isProjective R D).lift ((isProjective R C).ι ⋙ corestrict f) _).Linear R)

/-- Corestriction followed by the forgetful functor to modules is the forgetful functor, with
identity components. -/
noncomputable def corestrictCompForget₂Iso (f : C →ₗc[R] D) :
    corestrict.{u, v, w, x} f ⋙ forget₂ (FGComoduleCat.{u, w, x} R D) (ModuleCat.{x} R) ≅
      forget₂ (FGComoduleCat.{u, v, x} R C) (ModuleCat.{x} R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The components of `corestrictCompForget₂Iso` are identities. -/
@[simp]
theorem corestrictCompForget₂Iso_hom_app (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    (corestrictCompForget₂Iso f).hom.app M = 𝟙 _ :=
  (rfl)

/-- The inverse components of `corestrictCompForget₂Iso` are identities. -/
@[simp]
theorem corestrictCompForget₂Iso_inv_app (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    (corestrictCompForget₂Iso f).inv.app M = 𝟙 _ :=
  (rfl)

variable [IsNoetherianRing R] [Module.Flat R C] [Module.Flat R D]

/-- Corestriction of finite comodules over a Noetherian ring preserves finite limits. -/
instance (f : C →ₗc[R] D) : PreservesFiniteLimits (corestrict.{u, v, w, x} f) :=
  have := preservesFiniteLimits_of_natIso (corestrictCompForget₂Iso.{u, v, w, x} f).symm
  preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (FGComoduleCat.{u, w, x} R D) (ModuleCat.{x} R))

/-- Corestriction of finite comodules over a Noetherian ring preserves finite colimits. -/
instance (f : C →ₗc[R] D) : PreservesFiniteColimits (corestrict.{u, v, w, x} f) :=
  have := preservesFiniteColimits_of_natIso (corestrictCompForget₂Iso.{u, v, w, x} f).symm
  preservesFiniteColimits_of_reflects_of_preserves _
    (forget₂ (FGComoduleCat.{u, w, x} R D) (ModuleCat.{x} R))

end FGComoduleCat

end TauCeti
