/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive

/-!
# Exactness of corestriction of comodules

Corestriction of right comodules along a coalgebra morphism `f : C → D`
(`TauCeti.ComoduleCat.corestrict`) leaves the underlying modules and linear maps unchanged:
followed by the forgetful functor to modules it is the forgetful functor
(`TauCeti.ComoduleCat.corestrictCompForget₂Iso`). Over a flat coalgebra, comodules form an abelian
category whose forgetful functor to modules is exact and faithful, hence reflects finite limits
and colimits. So corestriction to a flat coalgebra preserves finite colimits, and if the source
coalgebra is flat as well, it preserves finite limits. In particular corestriction between flat
coalgebras sends short exact sequences of comodules to short exact sequences
(`CategoryTheory.ShortComplex.ShortExact.map_of_exact`).

For a homomorphism `N → G` of flat affine group schemes, with coordinate bialgebra map
`O(G) → O(N)`, this is the exactness of restricting representations from `G` to `N`, which
makes the restriction maps in rational cohomology compatible with the long exact sequences.
The finitely generated analogue is `TauCeti.FGComoduleCat.corestrictCompForget₂Iso`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ComoduleCat

universe u v w x

variable {R : Type u} [CommRing R]
variable {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Corestriction followed by the forgetful functor to modules is the forgetful functor, with
identity components. -/
noncomputable def corestrictCompForget₂Iso (f : C →ₗc[R] D) :
    corestrict.{u, v, w, x} f ⋙ forget₂ (ComoduleCat.{u, w, x} R D) (ModuleCat.{x} R) ≅
      forget₂ (ComoduleCat.{u, v, x} R C) (ModuleCat.{x} R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The components of `corestrictCompForget₂Iso` are identities. -/
@[simp]
theorem corestrictCompForget₂Iso_hom_app (f : C →ₗc[R] D) (M : ComoduleCat.{u, v, x} R C) :
    (corestrictCompForget₂Iso f).hom.app M = 𝟙 _ :=
  (rfl)

/-- The inverse components of `corestrictCompForget₂Iso` are identities. -/
@[simp]
theorem corestrictCompForget₂Iso_inv_app (f : C →ₗc[R] D) (M : ComoduleCat.{u, v, x} R C) :
    (corestrictCompForget₂Iso f).inv.app M = 𝟙 _ :=
  (rfl)

variable [Module.Flat R D]

/-- Corestriction of comodules to a flat coalgebra preserves finite colimits. -/
instance (f : C →ₗc[R] D) : PreservesFiniteColimits (corestrict.{u, v, w, x} f) :=
  have := preservesFiniteColimits_of_natIso (corestrictCompForget₂Iso.{u, v, w, x} f).symm
  preservesFiniteColimits_of_reflects_of_preserves _
    (forget₂ (ComoduleCat.{u, w, x} R D) (ModuleCat.{x} R))

variable [Module.Flat R C]

/-- Corestriction of comodules between flat coalgebras preserves finite limits. -/
instance (f : C →ₗc[R] D) : PreservesFiniteLimits (corestrict.{u, v, w, x} f) :=
  have := preservesFiniteLimits_of_natIso (corestrictCompForget₂Iso.{u, v, w, x} f).symm
  preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ComoduleCat.{u, w, x} R D) (ModuleCat.{x} R))

end TauCeti.ComoduleCat
