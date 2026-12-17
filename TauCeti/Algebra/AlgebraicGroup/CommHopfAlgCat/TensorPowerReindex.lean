/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits

/-!
# Reindexing finite coproducts of commutative Hopf algebras

A finite coproduct is the universal object receiving a morphism from each factor.
For copies of a commutative Hopf algebra over a commutative ring, this gives the
categorical model of the finite tensor power. Use `Sigma.map'` with identity maps
on the factors to reindex along a function between finite types. The underlying
coalgebra map transports comodule coactions by corestriction in categorical Hecke data.

## Main results

* `CommHopfAlgCat.instHasFiniteCoproducts`: commutative Hopf algebras have finite coproducts.
* `CommHopfAlgCat.sigmaConstIsoBaseRing`: the coproduct of an empty family of copies is
  isomorphic to the base ring.

## References

* `commHopfAlgCatEquivCogrpCommAlgCat` identifies commutative Hopf algebras with cogroup
  objects in commutative algebras.
* `Mathlib.CategoryTheory.Limits.Shapes.Products` provides the coproduct reindexing API.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CommHopfAlgCat

universe u v w

/-- Finite products of group objects give finite coproducts of commutative Hopf algebras. -/
instance instHasFiniteCoproducts (R : Type u) [CommRing R] :
    HasFiniteCoproducts (CommHopfAlgCat.{v} R) where
  out n := by
    have transfer {C : Type _} [Category C]
        (e : CommHopfAlgCat.{v} R ≌ Cᵒᵖ) (h : HasFiniteProducts C) :
        HasColimitsOfShape (Discrete (Fin n)) (CommHopfAlgCat.{v} R) := by
      let _ := hasFiniteCoproducts_opposite (C := C)
      exact Adjunction.hasColimitsOfShape_of_equivalence e.functor
    -- Infer the group category with the Cartesian structure used by the equivalence.
    refine transfer (commHopfAlgCatEquivCogrpCommAlgCat R) ⟨fun k => ?_⟩
    let _ : HasLimitsOfShape (Discrete (Fin k)) (CommAlgCat.{v} R)ᵒᵖ :=
      hasLimitsOfShape_opposite_iff.mpr inferInstance
    infer_instance

/-- The coproduct of an empty family of copies of a Hopf algebra is the base ring. -/
noncomputable def sigmaConstIsoBaseRing {R : Type u} [CommRing R]
    (H : CommHopfAlgCat.{u} R) (I : Type w) [IsEmpty I] :
    (∐ fun _ : I => H) ≅ of R R where
  hom := Sigma.desc fun i => isEmptyElim i
  inv := ofHom (Bialgebra.unitBialgHom R _)
  hom_inv_id := Sigma.hom_ext _ _ fun i => isEmptyElim i
  inv_hom_id := CommHopfAlgCat.hom_ext BialgHom.ext_of_ring

end CommHopfAlgCat
