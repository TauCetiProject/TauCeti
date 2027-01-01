/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coroot
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot
import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Points
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer

/-!
# The split maximal torus of a toral extension

Let `G` be the group scheme over `ℤ` of a toral extension `E : D.ToralExtension (Fin r)` of a
Chevalley datum `D`, with a torus whose coordinates are indexed by `Fin r`. This torus is a closed
split torus of `G` and is its own centralizer on the points over every algebraically closed field.
So it is a split maximal torus of `G`. Its coroots, taken with respect to the root datum of `E`, are
the coroots of `D`.

`SplitMaximalTorus` numbers the coordinates of a torus, which is why the index type is `Fin r`. For a
toral extension with another finite index type, first change the coordinates by
`ToralExtension.map`. This does not change `G`, by `ToralExtension.definingIdeal_map`.

## Main definitions

* `ToralExtension.splitMaximalTorus`: the split maximal torus.

## Main results

* `ToralExtension.mulEquiv_mapDomain_splitMaximalTorus_coordinateMap`:
  on points, it is the torus of `E`.
* `ToralExtension.mulEquiv_corootPoints_splitMaximalTorus`: its
  coroots.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 1.13.
* B. Conrad, *Reductive group schemes*, Definition 3.2.1 and Theorem 5.1.13.

The construction follows `ChevalleyDatum.splitMaximalTorus` and
`ChevalleyDatum.mulEquiv_corootPoints_splitMaximalTorus` in `Chevalley.Torus.Maximal`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

universe v

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {r : ℕ}
  (E : D.ToralExtension (Fin r))

/-- **The split maximal torus of the group scheme of a toral extension over `ℤ`.** It is the larger
torus. -/
noncomputable def splitMaximalTorus : SplitMaximalTorus ℤ E.coordinateHopfAlgebra r :=
  .ofCentralizerLe E.torusCoordinateMap E.torusCoordinateMap_surjective fun k _ _ _ ↦
    have : Infinite k := IsAlgClosed.instInfinite
    SplitTorus.centralizer_range_mapDomain_le_range _
      ((E.pointsPresentation k).mulEquiv (A := CommAlgCat.of ℤ k)) _
      (E.mulEquiv_mapDomain_torusCoordinateMap k) (E.centralizer_range_torusPoints k)

/-- The split maximal torus is the torus of `E`, with lifted coordinate indices. -/
@[simp]
theorem splitMaximalTorus_coordinateMap :
    E.splitMaximalTorus.coordinateMap =
      E.torusCoordinateMap ≫ (SplitTorus.uliftCoordinateRingIso ℤ r).hom := by
  rw [splitMaximalTorus, SplitMaximalTorus.ofCentralizerLe_coordinateMap]

/-- On points, the split maximal torus is the torus of `E` at the lifted indices. -/
-- Apply before `BialgHom.mapDomain_apply` expands point precomposition.
@[simp↓]
theorem mulEquiv_mapDomain_splitMaximalTorus_coordinateMap (A : Type v) [CommRing A] [Algebra ℤ A]
    (q : WithConv (MonoidAlgebra ℤ (Multiplicative (ULift.{0} (Fin r) →₀ ℤ)) →ₐ[ℤ] A)) :
    (E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (E.splitMaximalTorus.coordinateMap.hom.mapDomain q) =
    E.torusPoints A fun i ↦ SplitTorus.pointsMulEquiv q (ULift.up i) := by
  rw [splitMaximalTorus_coordinateMap, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, mulEquiv_mapDomain_torusCoordinateMap]
  congr 1
  ext1 i
  exact SplitTorus.pointsMulEquiv_mapDomain_uliftCoordinateRingIso ℤ _ q i

/-- The coroots of the split maximal torus are the coroots of `D`. -/
@[simp]
theorem mulEquiv_corootPoints_splitMaximalTorus (γ : Fin t.numRoots) (A : Type v) [CommRing A]
    [Algebra ℤ A] (c : Aˣ) :
    (E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (E.splitMaximalTorus.corootPoints E.coordinateRootDatum γ c) =
    E.pointsInclusion A (D.corootPoints γ A c) := by
  rw [SplitMaximalTorus.corootPoints_def, SplitMaximalTorus.cocharacter_def,
    BialgHom.pointsHom_cocharacter, mulEquiv_mapDomain_splitMaximalTorus_coordinateMap,
    corootPoints_eq_torusPoints, pointsInclusion_torusPoints]
  congr 1
  ext i
  -- The coordinate `i` of the coroot is its value at the character of the coordinate `i`.
  rw [torusPointMap_apply, ← weightLatticeBasis_repr_restrictWeightLattice,
    torusCharacter_corootParameter]
  simpa using congrArg Units.val (DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom
    (E.coordinateRootDatum.toLinearMap.coweightCocharacter (E.coordinateRootDatum.coroot γ)) c
    (.ofAdd (Finsupp.single (ULift.up i) 1)))

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension
