/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian

/-!
# Corestriction preserves monomorphisms

The underlying linear map does not change under corestriction.
-/

public section

open CategoryTheory

namespace TauCeti.ComoduleCat

universe a b c d

variable {R : Type a} [CommRing R] {C : Type b} [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [Module.Flat R C] {D : Type c} [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Corestriction along a coalgebra map from a flat coalgebra preserves monomorphisms. -/
instance (f : C →ₗc[R] D) : (corestrict.{a, b, c, d} f).PreservesMonomorphisms where
  preserves g _ := (forget₂ _ (ModuleCat.{d} R)).mono_of_mono_map
    ((forget₂ _ (ModuleCat.{d} R)).map_mono g)

end TauCeti.ComoduleCat
