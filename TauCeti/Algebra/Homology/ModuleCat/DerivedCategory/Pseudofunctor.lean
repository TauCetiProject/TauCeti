/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.RestrictScalars

/-!
# The pseudofunctor sending a commutative ring to its derived category

The derived categories `D(R)` of modules over commutative rings form a contravariant pseudofunctor
`CommRingCat.derivedRestrictScalarsPseudofunctor`, through derived restriction of scalars, as the
categories of modules do in Mathlib (`CommRingCat.moduleCatRestrictScalarsPseudofunctor`). No
resolutions are involved, since restriction of scalars is exact.

An object of its Grothendieck construction `CategoryTheory.Pseudofunctor.CoGrothendieck` is a pair
of a ring `R` and an object of `D(R)`. A morphism from `(R, K)` to `(S, L)` is a ring homomorphism
`R → S` together with a morphism from `K` to the restriction of scalars of `L` in `D(R)`. This is
the category in which constructions attaching an object of `D(R)` to a ring `R` are functorial.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe w v u

/-- **The pseudofunctor of derived categories.** It sends a commutative ring `R` to the derived
category of `R`-modules, and is contravariant through derived restriction of scalars. The body is
exposed so that an object of its value at `R` is an object of `D(R)`. -/
@[expose, simps! obj map mapId mapComp]
def CommRingCat.derivedRestrictScalarsPseudofunctor
    [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{v} R)] :
    Pseudofunctor (LocallyDiscrete CommRingCat.{u}ᵒᵖ) Cat :=
  LocallyDiscrete.mkPseudofunctor
    (fun R ↦ Cat.of (DerivedCategory (ModuleCat.{v} R.unop)))
    (fun f ↦ (ModuleCat.restrictScalars.{v} f.unop.hom).mapDerivedCategory.toCatHom)
    (fun R ↦ Cat.Hom.isoMk (restrictScalarsIdMapDerivedCategoryIso R.unop))
    (fun f g ↦ Cat.Hom.isoMk (g.unop.hom.restrictScalarsCompMapDerivedCategoryIso f.unop.hom))
    (fun f g h ↦ by
      ext1
      simpa using h.unop.hom.restrictScalarsCompMapDerivedCategoryIso_associativity' g.unop.hom
        f.unop.hom)
    (fun f ↦ by
      ext1
      simpa using f.unop.hom.restrictScalarsCompMapDerivedCategoryIso_left_unitality')
    (fun f ↦ by
      ext1
      simpa using f.unop.hom.restrictScalarsCompMapDerivedCategoryIso_right_unitality')
