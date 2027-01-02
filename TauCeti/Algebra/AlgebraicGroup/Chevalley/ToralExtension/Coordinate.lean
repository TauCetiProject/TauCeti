/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Coordinate
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points

/-!
# The torus of a toral extension on coordinate algebras

Let `E` be a toral extension of a Chevalley datum `D`, with torus `T`, and let `G_D ⊆ G` be the
group schemes over `ℤ` of `D` and of `E`. This file names the homomorphisms of Hopf algebras
`ℤ[G] → ℤ[T]` and `ℤ[G] → ℤ[G_D]` of the closed immersions `T → G` and `G_D → G`, and computes them
on points. The torus `T_D` of `D` maps to `G` through `T`, by restriction of characters.

## Main definitions

* `ToralExtension.torusCoordinateMap`: the homomorphism `ℤ[G] → ℤ[T]`.
* `ToralExtension.inclusionCoordinateMap`: the homomorphism `ℤ[G] → ℤ[G_D]`.

## Main results

* `ToralExtension.torus_eq_eqToHom_comp_hopfSpec_map` and
  `ToralExtension.groupSchemeInclusion_eq_hopfSpec_map`: their spectra are the closed immersions.
* `ToralExtension.mulEquiv_mapDomain_torusCoordinateMap` and
  `ToralExtension.mulEquiv_mapDomain_inclusionCoordinateMap`: on points they are
  `ToralExtension.torusPoints` and `ToralExtension.pointsInclusion`.
* `ToralExtension.inclusionCoordinateMap_comp_torusCoordinateMap`: the torus of `D` in `G` is the
  composite of `T_D → T → G`.
* `ToralExtension.torusCoordinateMap_map` and `ToralExtension.inclusionCoordinateMap_map`: both
  homomorphisms after a change of coordinates on the torus.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 1.13.

The torus is treated as in `Chevalley.Torus.Coordinate` (The Tau Ceti contributors, Richard Eager),
whose central declaration is `ChevalleyDatum.torusCoordinateMap`.
-/

public section

open CategoryTheory WithConv

universe v

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {κ : Type}

section Finite

variable [Finite κ] (E : D.ToralExtension κ)

/-! ### The inclusion of the group scheme of `D` -/

/-- The inclusion `G_D → G`, as a homomorphism of coordinate Hopf algebras. -/
noncomputable def inclusionCoordinateMap : E.coordinateHopfAlgebra ⟶ D.coordinateHopfAlgebra :=
  CommHopfAlgCat.quotientMapOfLe _ E.definingIdeal_le

/-- The inclusion is the quotient map between two quotients of the coordinate algebra of `GLₙ`. -/
theorem inclusionCoordinateMap_def :
    E.inclusionCoordinateMap = CommHopfAlgCat.quotientMapOfLe _ E.definingIdeal_le :=
  (rfl)

/-- The closed immersion `G_D → G` is the spectrum of `inclusionCoordinateMap`. -/
theorem groupSchemeInclusion_eq_hopfSpec_map :
    E.groupSchemeInclusion =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map E.inclusionCoordinateMap.op := by
  rw [groupSchemeInclusion_def, CommHopfAlgCat.quotientSpecMapOfLe_def, inclusionCoordinateMap_def]

/-- `inclusionCoordinateMap` is surjective. So `G_D` is a closed subgroup of `G`. -/
theorem inclusionCoordinateMap_surjective : Function.Surjective E.inclusionCoordinateMap.hom :=
  CommHopfAlgCat.quotientMapOfLe_surjective _ E.definingIdeal_le

/-- The inclusion is compatible with the quotient maps from the coordinate algebra of `GLₙ`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_inclusionCoordinateMap :
    CommHopfAlgCat.mkQuotient _ _ ≫ E.inclusionCoordinateMap = CommHopfAlgCat.mkQuotient _ _ :=
  CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe _ E.definingIdeal_le

/-- The inclusion `G_D → G` does not depend on the coordinates of the larger torus. -/
@[reassoc (attr := simp)]
theorem inclusionCoordinateMap_map {κ' : Type} [Finite κ'] (f : (κ → ℤ) ≃ₗ[ℤ] (κ' → ℤ)) :
    eqToHom (E.coordinateHopfAlgebra_map f).symm ≫ (E.map f).inclusionCoordinateMap =
      E.inclusionCoordinateMap := by
  apply CommHopfAlgCat.mkQuotient_hom_ext
  rw [← Category.assoc, CommHopfAlgCat.mkQuotient_comp_eqToHom (E.definingIdeal_map f),
    mkQuotient_comp_inclusionCoordinateMap, mkQuotient_comp_inclusionCoordinateMap]

/-- On points over a commutative ring `A`, `inclusionCoordinateMap` is `E.pointsInclusion A`. -/
-- With plain `simp` this never applies, because `mapDomain_apply` rewrites the left side first.
@[simp↓]
theorem mulEquiv_mapDomain_inclusionCoordinateMap (A : Type v) [CommRing A] [Algebra ℤ A]
    (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    (E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (E.inclusionCoordinateMap.hom.mapDomain q) =
    E.pointsInclusion A ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) q) := by
  apply Subtype.ext
  rw [GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_mapDomain, coe_pointsInclusion,
    mkQuotient_comp_inclusionCoordinateMap,
    GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_apply,
    CommHopfAlgCat.coe_quotientPointsHom]

/-! ### The torus -/

/-- The torus of a toral extension, as a homomorphism of coordinate Hopf algebras. -/
noncomputable def torusCoordinateMap : E.coordinateHopfAlgebra ⟶
    (DiagonalizableGroup.coordinateRing ℤ (SplitTorus.characterGroup κ)).obj :=
  UniversalEnvelopingAlgebra.kostantWeightTorusToralCoordinateMap (t.lieBasis ht).rootGenerator
    (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis E.weight

theorem torusCoordinateMap_def : E.torusCoordinateMap =
    UniversalEnvelopingAlgebra.kostantWeightTorusToralCoordinateMap (t.lieBasis ht).rootGenerator
      (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator D.basis E.weight :=
  (rfl)

/-- Composed with the quotient map from the coordinate algebra of `GLₙ`, the torus is the weight
torus of the weights of `E`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_torusCoordinateMap :
    CommHopfAlgCat.mkQuotient _ _ ≫ E.torusCoordinateMap =
      GeneralLinear.weightTorusCoordinateMap E.weight := by
  rw [torusCoordinateMap_def,
    UniversalEnvelopingAlgebra.mkQuotient_comp_kostantWeightTorusToralCoordinateMap]

/-- The torus of a toral extension is the spectrum of `torusCoordinateMap`. -/
theorem torus_eq_eqToHom_comp_hopfSpec_map :
    E.torus = eqToHom (DiagonalizableGroup.groupScheme_def ℤ (SplitTorus.characterGroup _)) ≫
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map E.torusCoordinateMap.op := by
  refine (cancel_mono E.groupSchemeι).1 ?_
  rw [torus_comp_groupSchemeι, torusCoordinateMap_def,
    ← UniversalEnvelopingAlgebra.kostantWeightTorusToToral_def, groupSchemeι_def,
    UniversalEnvelopingAlgebra.kostantWeightTorusToToral_comp_ι]

/-- `torusCoordinateMap` is surjective. So the torus of a toral extension is a closed subgroup. -/
theorem torusCoordinateMap_surjective : Function.Surjective E.torusCoordinateMap.hom := by
  rw [torusCoordinateMap_def]
  exact UniversalEnvelopingAlgebra.kostantWeightTorusToralCoordinateMap_surjective_of_surjective
    _ _ _ _ _ _ _ _ (GeneralLinear.weightTorusCoordinateMap_surjective E.weight
      E.span_range_weight_eq_top)

/-- The torus of `E.map f` is the torus of `E`, composed with the isomorphism of split tori dual to
`f`. -/
@[reassoc (attr := simp)]
theorem torusCoordinateMap_map {κ' : Type} [Finite κ'] (f : (κ → ℤ) ≃ₗ[ℤ] (κ' → ℤ)) :
    eqToHom (E.coordinateHopfAlgebra_map f).symm ≫ (E.map f).torusCoordinateMap =
      E.torusCoordinateMap ≫ (DiagonalizableGroup.coordinateMap ℤ
        (SplitTorus.characterGroupMapOfLinearMap f.toLinearMap)).hom := by
  apply CommHopfAlgCat.mkQuotient_hom_ext
  rw [← Category.assoc, CommHopfAlgCat.mkQuotient_comp_eqToHom (E.definingIdeal_map f),
    mkQuotient_comp_torusCoordinateMap, mkQuotient_comp_torusCoordinateMap_assoc,
    ← GeneralLinear.weightTorusCoordinateMap_linearMap]
  exact congrArg _ (funext (E.map_weight f))

/-- **The torus of `D` maps to `G` through the larger torus**, by restriction of characters. -/
@[reassoc (attr := simp)]
theorem inclusionCoordinateMap_comp_torusCoordinateMap :
    E.inclusionCoordinateMap ≫ D.torusCoordinateMap =
      E.torusCoordinateMap ≫ (DiagonalizableGroup.coordinateMap ℤ
        (SplitTorus.characterGroupMapOfLinearMap E.restrict)).hom := by
  have h := GeneralLinear.weightTorusCoordinateMap_linearMap (R := ℤ) E.restrict E.weight
  simp only [restrict_weight] at h
  apply CommHopfAlgCat.mkQuotient_hom_ext
  rw [mkQuotient_comp_inclusionCoordinateMap_assoc, mkQuotient_comp_torusCoordinateMap_assoc,
    D.mkQuotient_comp_torusCoordinateMap, h]

end Finite

/-- On points over a commutative ring `A`, `torusCoordinateMap` is `E.torusPoints A`. -/
-- With plain `simp` this never applies, because `mapDomain_apply` rewrites the left side first.
@[simp↓]
theorem mulEquiv_mapDomain_torusCoordinateMap [Fintype κ] (E : D.ToralExtension κ) (A : Type v)
    [CommRing A] [i : Algebra ℤ A]
    (q : WithConv (MonoidAlgebra ℤ (Multiplicative (κ →₀ ℤ)) →ₐ[ℤ] A)) :
    (E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (E.torusCoordinateMap.hom.mapDomain q) = E.torusPoints A (SplitTorus.pointsMulEquiv q) := by
  apply Subtype.ext
  rw [GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_mapDomain_eq_diagonal _
    E.mkQuotient_comp_torusCoordinateMap, coe_torusPoints]

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension
