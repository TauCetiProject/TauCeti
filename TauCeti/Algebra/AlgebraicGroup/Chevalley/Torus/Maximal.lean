/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coroot
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# The split maximal torus of a Chevalley group scheme

Let `D` be a Chevalley datum. The torus of its group scheme `G_D` over `ℤ` is a closed split torus
and is its own centralizer on the points over every algebraically closed field. So it is a maximal
torus of every geometric fiber, which makes it a split maximal torus of `G_D`. Its coroots, taken
with respect to the root datum of `D`, are the coroots of `D`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.splitMaximalTorus`: the split maximal torus of `G_D`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_mapDomain_splitMaximalTorus_coordinateMap`: on points,
  it is the torus of `D`.
* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_pointsHom_cocharacter_splitMaximalTorus`: its
  cocharacters on points, in coordinates.
* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_corootPoints_splitMaximalTorus`: its coroots.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 1.13.
* B. Conrad, *Reductive group schemes*, Definition 3.2.1 and Theorem 5.1.13.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- **The split maximal torus of a Chevalley group scheme over `ℤ`.** It is the torus of `D`, with
the coordinates given by the chosen basis of the weight lattice of `D`. -/
noncomputable def splitMaximalTorus : SplitMaximalTorus ℤ D.coordinateHopfAlgebra t.rank :=
  .ofCentralizerLe D.torusCoordinateMap D.torusCoordinateMap_surjective fun k _ _ _ ↦
    have : Infinite k := IsAlgClosed.instInfinite
    Subgroup.centralizer_range_le_range_of_comp_eq (d' := D.torusPoints k)
      (s := (SplitTorus.pointsMulEquiv (R := ℤ)).toMonoidHom)
      (e := ((D.pointsPresentation k).mulEquiv (A := CommAlgCat.of ℤ k)).toMonoidHom)
      (MonoidHom.ext (D.mulEquiv_mapDomain_torusCoordinateMap k)) (MulEquiv.injective _)
      (MulEquiv.surjective _) (D.centralizer_range_torusPoints k).le

/-- The split maximal torus of `D` is its torus, with lifted coordinate indices. -/
@[simp]
theorem splitMaximalTorus_coordinateMap :
    D.splitMaximalTorus.coordinateMap =
      D.torusCoordinateMap ≫ (SplitTorus.uliftCoordinateRingIso ℤ t.rank).hom := by
  rw [splitMaximalTorus, SplitMaximalTorus.ofCentralizerLe_coordinateMap]

/-- On points, the split maximal torus of `D` is the torus of `D` at the lifted indices. -/
-- Apply before `BialgHom.mapDomain_apply` expands point precomposition.
@[simp↓]
theorem mulEquiv_mapDomain_splitMaximalTorus_coordinateMap (A : Type v) [CommRing A] [Algebra ℤ A]
    (q : WithConv (MonoidAlgebra ℤ (Multiplicative (ULift.{0} (Fin t.rank) →₀ ℤ)) →ₐ[ℤ] A)) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (D.splitMaximalTorus.coordinateMap.hom.mapDomain q) =
    D.torusPoints A fun i ↦ SplitTorus.pointsMulEquiv q (ULift.up i) := by
  rw [splitMaximalTorus, SplitMaximalTorus.mapDomain_ofCentralizerLe_coordinateMap,
    mulEquiv_mapDomain_torusCoordinateMap, MulEquiv.apply_symm_apply]

/-- The cocharacter of the split maximal torus of `D` for a coweight `y` sends a unit `u` to the
torus point whose `i`-th coordinate is `u` to the power of the value of `y` at the basis vector
`i`. -/
@[simp]
theorem mulEquiv_pointsHom_cocharacter_splitMaximalTorus
    (y : Module.Dual ℤ (ULift.{0} (Fin t.rank) →₀ ℤ)) (A : Type v) [CommRing A] [Algebra ℤ A]
    (u : Aˣ) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) (Cocharacter.pointsHom A
      (D.splitMaximalTorus.cocharacter D.coordinateRootDatum y) u) =
    D.torusPoints A fun i ↦ u ^ y (Finsupp.single (ULift.up i) 1) := by
  rw [SplitMaximalTorus.pointsHom_cocharacter_eq_mapDomain,
    mulEquiv_mapDomain_splitMaximalTorus_coordinateMap, MulEquiv.apply_symm_apply]
  congr 1
  ext i
  simp

/-- The coroots of the split maximal torus of `D` are the coroots of `D`. -/
@[simp]
theorem mulEquiv_corootPoints_splitMaximalTorus (γ : Fin t.numRoots) (A : Type v) [CommRing A]
    [Algebra ℤ A] (c : Aˣ) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (D.splitMaximalTorus.corootPoints D.coordinateRootDatum γ c) = D.corootPoints γ A c := by
  rw [SplitMaximalTorus.corootPoints_def, mulEquiv_pointsHom_cocharacter_splitMaximalTorus,
    corootPoints_eq_torusPoints]
  congr 1
  ext i
  simp

end TauCeti.DynkinType.ChevalleyDatum
