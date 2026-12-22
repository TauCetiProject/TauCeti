/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Finite projective difference modules and integer actions

For an integer action on `R`, the generator determines a difference ring. The two equivalences
from its difference modules to equivariant modules and to skew Laurent modules restrict to
finite projectives. In both descriptions the condition is on the underlying `R`-module,
not on the module over the operator ring. In particular over a field these are exactly the
finite-dimensional objects, by `TauCeti.FrobeniusModuleCat.isFG_eq_isFiniteProjective`.

The restrictions use `CategoryTheory.Equivalence.congrFullSubcategory` and the underlying
module comparisons of `TauCeti.FrobeniusModuleCat.equivariantEquivalence` and
`TauCeti.FrobeniusModuleCat.skewLaurentEquivalence`.
-/

public noncomputable section

open CategoryTheory Multiplicative SkewMonoidAlgebra

universe u

namespace TauCeti.FrobeniusModuleCat

variable (R : Type u) [CommRing R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))

/-- Finite projective difference modules are equivalent to integer-equivariant modules
whose underlying `R`-module is finite projective. -/
-- The morphism formulas use the underlying objects of the restriction definitionally.
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom]
def equivariantEquivalenceFiniteProjective :
    (isFiniteProjective (σ : R →+* R)).FullSubcategory ≌
      ((finiteProjectiveModules R).inverseImage
        (EquivariantModuleCat.toModuleCat R (Multiplicative ℤ))).FullSubcategory :=
  (equivariantEquivalence R).congrFullSubcategory <| by
    rw [isFiniteProjective_eq_inverseImage]
    ext M
    exact (finiteProjectiveModules R).prop_iff_of_iso ((equivariantForgetIso R).app M)

/-- Finite projective difference modules are equivalent to skew Laurent modules which
become finite projective after restriction to the coefficients. -/
-- As above, retain the underlying objects definitionally for the morphism formulas.
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom]
def skewLaurentEquivalenceFiniteProjective :
    (isFiniteProjective (σ : R →+* R)).FullSubcategory ≌
      ((finiteProjectiveModules R).inverseImage
        (ModuleCat.restrictScalars (singleOneRingHom (G := Multiplicative ℤ)))).FullSubcategory :=
  (skewLaurentEquivalence R).congrFullSubcategory <| by
    rw [isFiniteProjective_eq_inverseImage]
    ext M
    exact (finiteProjectiveModules R).prop_iff_of_iso (skewLaurentRestrictScalarsIso M).symm

end TauCeti.FrobeniusModuleCat
