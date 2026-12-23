/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.Equivalence

/-!
# Finite projective difference modules and integer actions

For an integer action on `R`, the generator determines a difference ring. The two equivalences
from its difference modules to equivariant modules and to skew Laurent modules restrict to
finite projectives. In both descriptions the condition is on the underlying `R`-module,
not on the module over the operator ring. In particular over a field these are exactly the
finite-dimensional objects, by `TauCeti.FrobeniusModuleCat.isFG_eq_isFiniteProjective`.

More generally, any isomorphism-invariant property of the underlying module gives such
restrictions. They use `CategoryTheory.Equivalence.congrFullSubcategory` and the underlying
module comparisons of `TauCeti.FrobeniusModuleCat.equivariantEquivalence` and
`TauCeti.FrobeniusModuleCat.skewLaurentEquivalence`.
-/

public noncomputable section

open CategoryTheory Multiplicative SkewMonoidAlgebra

universe u

namespace TauCeti.FrobeniusModuleCat

variable (R : Type u) [CommRing R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))

-- The map, unit and counit equalities below need the restricted functors' underlying
-- objects to reduce definitionally to those of the ambient functors, not just up to equality.
section

variable (P : ObjectProperty (ModuleCat.{u} R)) [P.IsClosedUnderIsomorphisms]

/-- Restrict the integer-action comparison to a property `P` of the underlying module.
Pass `rfl` for the inverse image itself, or identify a named property `Q` with it via `h`. -/
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom
  unitIso_hom_app_hom unitIso_inv_app_hom counitIso_hom_app_hom counitIso_inv_app_hom]
def equivariantFullSubcategoryEquivalence
    {Q : ObjectProperty (FrobeniusModuleCat (σ : R →+* R))}
    (h : Q = P.inverseImage (forget (σ : R →+* R))) :
    Q.FullSubcategory ≌
      (P.inverseImage (EquivariantModuleCat.toModuleCat R (Multiplicative ℤ))).FullSubcategory :=
  (equivariantEquivalence R).congrFullSubcategory
    ((P.inverseImage_eq_of_iso (equivariantForgetIso R)).trans h.symm)

/-- Restrict the skew Laurent comparison to a property `P` tested after restriction of
scalars to `R`, with `Q` the corresponding property of difference modules. -/
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom
  unitIso_hom_app_hom unitIso_inv_app_hom counitIso_hom_app_hom counitIso_inv_app_hom]
def skewLaurentFullSubcategoryEquivalence
    {Q : ObjectProperty (FrobeniusModuleCat (σ : R →+* R))}
    (h : Q = P.inverseImage (forget (σ : R →+* R))) :
    Q.FullSubcategory ≌ (P.inverseImage
      (ModuleCat.restrictScalars (singleOneRingHom (G := Multiplicative ℤ)))).FullSubcategory :=
  (skewLaurentEquivalence R).congrFullSubcategory <| by
    rw [h]
    ext M
    exact P.prop_iff_of_iso (skewLaurentRestrictScalarsIso M).symm

end

/-- Finite projective difference modules are equivalent to integer-equivariant modules
whose underlying `R`-module is finite projective. -/
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom
  unitIso_hom_app_hom unitIso_inv_app_hom counitIso_hom_app_hom counitIso_inv_app_hom]
def equivariantFiniteProjectiveEquivalence :
    (isFiniteProjective (σ : R →+* R)).FullSubcategory ≌
      ((finiteProjectiveModules R).inverseImage
        (EquivariantModuleCat.toModuleCat R (Multiplicative ℤ))).FullSubcategory :=
  equivariantFullSubcategoryEquivalence R (finiteProjectiveModules R)
    (isFiniteProjective_eq_inverseImage _)

/-- Finite projective difference modules are equivalent to skew Laurent modules which
become finite projective after restriction to the coefficients. -/
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom
  unitIso_hom_app_hom unitIso_inv_app_hom counitIso_hom_app_hom counitIso_inv_app_hom]
def skewLaurentFiniteProjectiveEquivalence :
    (isFiniteProjective (σ : R →+* R)).FullSubcategory ≌
      ((finiteProjectiveModules R).inverseImage
        (ModuleCat.restrictScalars (singleOneRingHom (G := Multiplicative ℤ)))).FullSubcategory :=
  skewLaurentFullSubcategoryEquivalence R (finiteProjectiveModules R)
    (isFiniteProjective_eq_inverseImage _)

end TauCeti.FrobeniusModuleCat
