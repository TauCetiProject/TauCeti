/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Module
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Condensed.Epi
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Exactness of the discrete and underlying functors

Evaluation at a point and the discrete functor are additive for preadditive coefficients
when weak sheafification exists. With sheafification the discrete functor preserves finite
limits and colimits. For modules over a ring both functors are exact.

## References

* The adjunction is `Condensed.discreteUnderlyingAdj`. The criterion for epimorphisms on
  extremally disconnected spaces is `CondensedMod.epi_iff_surjective_on_stonean`.
-/

public section

open CategoryTheory Limits Condensed

universe u w

namespace Condensed

variable (C : Type w) [Category.{u + 1} C]

/-- Evaluation at a point is additive for preadditive coefficients. -/
instance additive_underlying [Preadditive C] : (underlying C).Additive where
  map_add := rfl

/-- Evaluation at a point preserves finite limits as a right adjoint. -/
instance preservesFiniteLimits_underlying [HasWeakSheafify (coherentTopology CompHaus.{u}) C] :
    PreservesFiniteLimits (underlying C) :=
  have := (discreteUnderlyingAdj C).rightAdjoint_preservesLimits
  inferInstance

/-- The discrete functor is additive for preadditive coefficients. -/
instance additive_discrete [Preadditive C] [HasWeakSheafify (coherentTopology CompHaus.{u}) C] :
    (discrete C).Additive :=
  (discreteUnderlyingAdj C).left_adjoint_additive

/-- The discrete functor preserves finite limits when sheafification exists. -/
instance preservesFiniteLimits_discrete [HasSheafify (coherentTopology CompHaus.{u}) C] :
    PreservesFiniteLimits (discrete C) :=
  inferInstanceAs (PreservesFiniteLimits (constantSheaf _ _))

/-- The discrete functor preserves finite colimits as a left adjoint. -/
instance preservesFiniteColimits_discrete [HasWeakSheafify (coherentTopology CompHaus.{u}) C] :
    PreservesFiniteColimits (discrete C) :=
  have := (discreteUnderlyingAdj C).leftAdjoint_preservesColimits
  inferInstance

end Condensed

namespace CondensedMod

variable (R : Type (u + 1)) [Ring R]

/-- A point is extremally disconnected, so evaluation at it preserves epimorphisms of condensed
modules. -/
instance preservesEpimorphisms_underlying :
    (underlying (ModuleCat.{u + 1} R)).PreservesEpimorphisms where
  preserves f hf := (ModuleCat.epi_iff_surjective _).mpr
    ((epi_iff_surjective_on_stonean R f).mp hf (Stonean.of PUnit.{u + 1}))

/-- Evaluation at a point is right exact on condensed modules. -/
instance preservesFiniteColimits_underlying :
    PreservesFiniteColimits (underlying (ModuleCat.{u + 1} R)) :=
  have := (underlying (ModuleCat.{u + 1} R)).preservesHomology_of_preservesEpis_and_kernels
  (underlying (ModuleCat.{u + 1} R)).preservesFiniteColimits_of_preservesHomology

end CondensedMod
