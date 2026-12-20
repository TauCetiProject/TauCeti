/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Exactness and injectives for induction

Corestriction preserves monomorphisms. The adjunction transfers injectivity to induction,
which also preserves homology when it preserves epimorphisms.
-/

public section

open CategoryTheory Limits TauCeti.ComoduleCat

section

universe u v w y

namespace CoalgHom

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [Module.Flat R C]
variable {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D] (f : C →ₗc[R] D)

local instance :
    (TauCeti.ComoduleCat.corestrict.{u, v, w, y} f).PreservesMonomorphisms where
  preserves g _ := (forget₂ _ (ModuleCat.{y} R)).mono_of_mono_map
    ((forget₂ _ (ModuleCat.{y} R)).map_mono g)

/-- Induction preserves injective comodules, because corestriction preserves monomorphisms. -/
instance preservesInjectiveObjects_inducedFunctor :
    (TauCeti.ComoduleCat.inducedFunctor.{u, v, w, max v y} f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TauCeti.ComoduleCat.inducedAdjunction f)

variable [Module.Flat R D]

/-- Induction is exact if it preserves epimorphisms. -/
instance preservesHomology_inducedFunctor
    [(TauCeti.ComoduleCat.inducedFunctor.{u, v, w, max v y} f).PreservesEpimorphisms] :
    (TauCeti.ComoduleCat.inducedFunctor.{u, v, w, max v y} f).PreservesHomology := by
  have : PreservesLimitsOfSize.{0, 0} (TauCeti.ComoduleCat.inducedFunctor.{u, v, w, max v y} f) :=
    (TauCeti.ComoduleCat.inducedAdjunction f).rightAdjoint_preservesLimits
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end CoalgHom

end
