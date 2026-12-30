/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate

/-!
# The torus of a Chevalley datum on coordinate algebras

Let `D` be a Chevalley datum with group scheme `G_D` over `ℤ`. We name the homomorphism of Hopf
algebras `ℤ[G_D] → ℤ[T_D]` of the split torus `D.torus`. On points over a commutative ring it gives
`D.torusPoints`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.torusCoordinateMap`: the homomorphism.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.torus_eq_eqToHom_comp_hopfSpec_map`: its spectrum is `D.torus`.
* `TauCeti.DynkinType.ChevalleyDatum.torusCoordinateMap_surjective`: it is surjective.
* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_mapDomain_torusCoordinateMap`: on points over a
  commutative ring it is `D.torusPoints`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 1.13.
-/

public section

open CategoryTheory WithConv

universe v

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The split torus of a Chevalley datum, as a homomorphism of coordinate Hopf algebras. -/
noncomputable def torusCoordinateMap : D.coordinateHopfAlgebra ⟶
    (DiagonalizableGroup.coordinateRing ℤ (SplitTorus.characterGroup (Fin t.rank))).obj :=
  UniversalEnvelopingAlgebra.kostantWeightTorusToralCoordinateMap (t.lieBasis ht).rootGenerator
    (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight

theorem torusCoordinateMap_def : D.torusCoordinateMap =
    UniversalEnvelopingAlgebra.kostantWeightTorusToralCoordinateMap (t.lieBasis ht).rootGenerator
      (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight :=
  (rfl)

/-- Composed with the quotient map from the coordinate algebra of `GLₙ`, the torus is the weight
torus of the coordinate weights. -/
@[simp]
theorem mkQuotient_comp_torusCoordinateMap :
    CommHopfAlgCat.mkQuotient _ _ ≫ D.torusCoordinateMap =
      GeneralLinear.weightTorusCoordinateMap D.coordinateWeight := by
  rw [torusCoordinateMap_def,
    UniversalEnvelopingAlgebra.mkQuotient_comp_kostantWeightTorusToralCoordinateMap]

/-- The torus of a Chevalley datum is the spectrum of `torusCoordinateMap`. -/
theorem torus_eq_eqToHom_comp_hopfSpec_map :
    D.torus = eqToHom (DiagonalizableGroup.groupScheme_def ℤ (SplitTorus.characterGroup _)) ≫
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map D.torusCoordinateMap.op := by
  refine (cancel_mono D.groupSchemeι).1 ?_
  rw [torus_comp_groupSchemeι, torusCoordinateMap_def,
    ← UniversalEnvelopingAlgebra.kostantWeightTorusToToral_def, groupSchemeι_def,
    UniversalEnvelopingAlgebra.kostantWeightTorusToToral_comp_ι]

/-- The torus of a Chevalley datum followed by the spectrum of a homomorphism of Hopf algebras is the
spectrum of the composite homomorphism. -/
theorem torus_comp_hopfSpec_map {Y : _root_.CommHopfAlgCat.{0} ℤ}
    (f : Y ⟶ D.coordinateHopfAlgebra) :
    D.torus ≫ (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map f.op =
      eqToHom (DiagonalizableGroup.groupScheme_def ℤ (SplitTorus.characterGroup _)) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map (f ≫ D.torusCoordinateMap).op := by
  rw [torus_eq_eqToHom_comp_hopfSpec_map, op_comp, Functor.map_comp]
  -- `D.groupScheme` is the spectrum of the coordinate algebra by definition, not syntactically.
  exact Category.assoc ..

/-- `torusCoordinateMap` is surjective. So the torus of a Chevalley datum is a closed subgroup. -/
theorem torusCoordinateMap_surjective : Function.Surjective D.torusCoordinateMap.hom := by
  rw [torusCoordinateMap_def]
  exact UniversalEnvelopingAlgebra.kostantWeightTorusToralCoordinateMap_surjective_of_surjective
    _ _ _ _ _ _ _ _ (GeneralLinear.weightTorusCoordinateMap_surjective D.coordinateWeight
      D.span_range_coordinateWeight_eq_top)

/-- On points over a commutative ring `A`, `torusCoordinateMap` is `D.torusPoints A`. -/
-- With plain `simp` this never applies, because `mapDomain_apply` rewrites the left side first.
@[simp↓]
theorem mulEquiv_mapDomain_torusCoordinateMap (A : Type v) [CommRing A] [i : Algebra ℤ A]
    (q : WithConv (MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)) →ₐ[ℤ] A)) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (D.torusCoordinateMap.hom.mapDomain q) = D.torusPoints A (SplitTorus.pointsMulEquiv q) := by
  -- `D.torusPoints A` uses the canonical `ℤ`-algebra structure on `A`.
  obtain rfl : i = Ring.toIntAlgebra A := Subsingleton.elim _ _
  apply Subtype.ext
  have h := GeneralLinear.pointsMulEquiv_mapPointsFunctor_weightTorusCoordinateMap
    D.coordinateWeight (CommAlgCat.of ℤ A) q
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply] at h
  rw [GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_mapDomain,
    mkQuotient_comp_torusCoordinateMap, coe_torusPoints,
    UniversalEnvelopingAlgebra.kostantTorusMatrix_apply]
  exact h

end TauCeti.DynkinType.ChevalleyDatum
