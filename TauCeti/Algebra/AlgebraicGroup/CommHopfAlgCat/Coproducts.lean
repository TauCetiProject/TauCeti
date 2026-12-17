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

Over a commutative ring, commutative Hopf algebras in the base-ring universe have
finite coproducts. The base ring is initial, so it represents the coproduct of
any empty family in this category.

## Main results

* `TauCeti.CommHopfAlgCat.instHasFiniteCoproducts` provides finite coproducts.
* `TauCeti.CommHopfAlgCat.isInitialSelf` identifies the base ring as an initial object.

## References

* `commHopfAlgCatEquivCogrpCommAlgCat` identifies commutative Hopf algebras with cogroup
  objects in commutative algebras.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.CommHopfAlgCat

universe u

/-- `CommHopfAlgCat R` has finite coproducts in the base-ring universe. -/
instance instHasFiniteCoproducts (R : Type u) [CommRing R] :
    HasFiniteCoproducts (CommHopfAlgCat.{u} R) where
  out n := by
    have transfer {C : Type _} [Category C]
        (e : CommHopfAlgCat.{u} R ≌ Cᵒᵖ) (h : HasFiniteProducts C) :
        HasColimitsOfShape (Discrete (Fin n)) (CommHopfAlgCat.{u} R) := by
      let _ := h
      let _ := hasFiniteCoproducts_opposite (C := C)
      exact Adjunction.hasColimitsOfShape_of_equivalence e.functor
    -- Infer the group category with the Cartesian structure used by the equivalence.
    refine transfer (commHopfAlgCatEquivCogrpCommAlgCat R) ⟨fun k => ?_⟩
    let _ : HasLimitsOfShape (Discrete (Fin k)) (CommAlgCat.{u} R)ᵒᵖ :=
      hasLimitsOfShape_opposite_iff.mpr inferInstance
    infer_instance

/-- The base ring is initial in the category of commutative Hopf algebras over it. -/
noncomputable def isInitialSelf (R : Type u) [CommRing R] :
    IsInitial (CommHopfAlgCat.of R R : CommHopfAlgCat.{u} R) :=
  IsInitial.ofUniqueHom (fun A => CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R A))
    (fun _ _ => CommHopfAlgCat.hom_ext BialgHom.ext_of_ring)

end TauCeti.CommHopfAlgCat
