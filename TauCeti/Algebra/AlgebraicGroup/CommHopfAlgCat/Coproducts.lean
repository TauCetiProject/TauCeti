/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits

/-!
# Finite coproducts of commutative Hopf algebras

Over a commutative ring, commutative Hopf algebras have finite coproducts.
The base ring is initial, so it represents the coproduct of any empty family.

## Main results

* `CommHopfAlgCat.instHasFiniteCoproducts` provides finite coproducts.
* `CommHopfAlgCat.isInitialSelf` identifies the base ring as an initial object.

## References

* `commHopfAlgCatEquivCogrpCommAlgCat` identifies commutative Hopf algebras with cogroup
  objects in commutative algebras.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CommHopfAlgCat

universe u

/-- `CommHopfAlgCat R` has finite coproducts. -/
instance instHasFiniteCoproducts (R : Type u) [CommRing R] :
    HasFiniteCoproducts (CommHopfAlgCat.{u} R) where
  out n := by
    let : HasFiniteProducts (Grp (CommAlgCat.{u} R)ᵒᵖ) := ⟨fun k => by
      let : HasLimitsOfShape (Discrete (Fin k)) (CommAlgCat.{u} R)ᵒᵖ :=
        hasLimitsOfShape_opposite_iff.mpr inferInstance
      infer_instance⟩
    let := hasFiniteCoproducts_opposite (C := Grp (CommAlgCat.{u} R)ᵒᵖ)
    exact Adjunction.hasColimitsOfShape_of_equivalence
      (commHopfAlgCatEquivCogrpCommAlgCat R).functor

/-- The base ring is initial in the category of commutative Hopf algebras over it. -/
noncomputable def isInitialSelf (R : Type u) [CommRing R] :
    IsInitial (of R R : CommHopfAlgCat.{u} R) :=
  IsInitial.ofUniqueHom (fun A => ofHom (Bialgebra.unitBialgHom R A))
    (fun _ _ => CommHopfAlgCat.hom_ext BialgHom.ext_of_ring)

end CommHopfAlgCat
