/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Maximal

/-!
# Cocharacters of the torus of a Chevalley datum

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ` and torus `T`. This file presents the
cocharacters of `T` on coordinate algebras, as morphisms `𝔾ₘ → 𝒢`, in the coordinates of the chosen
basis of the character lattice. So the theory of cocharacters of affine groups applies to them.
They are the cocharacters of the split maximal torus of `𝒢`
(`TauCeti.SplitMaximalTorus.cocharacter`), indexed by their coordinates.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.torusCocharacter`: a cocharacter of the torus, as a morphism
  `𝔾ₘ → 𝒢` of group schemes over `ℤ`, on coordinate algebras.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_pointsHom_torusCocharacter`: its value at a unit `u`
  is the torus point with coordinates `u ^ l i`.
* `TauCeti.DynkinType.ChevalleyDatum.torusCocharacter_eq_cocharacter`: it is the cocharacter of the
  split maximal torus for the coweight with coordinates `l`.
* `TauCeti.DynkinType.ChevalleyDatum.oppositeCocharacter_torusCocharacter`,
  `TauCeti.DynkinType.ChevalleyDatum.powCocharacter_torusCocharacter`: negation and integer
  multiples of `l` give the opposite cocharacter and the powers of the cocharacter.
* `TauCeti.DynkinType.ChevalleyDatum.torusCocharacter_injective`: distinct `l` give distinct
  cocharacters.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 1.13.
-/

public section

open CategoryTheory WithConv
open scoped LaurentPolynomial

universe v

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The coweight with coordinates `l`, as a functional on the character lattice. -/
private noncomputable def coweight (r : ℕ) :
    (Fin r → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (ULift.{0} (Fin r) →₀ ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift ≪≫ₗ Finsupp.llift ℤ ℤ ℤ _

private theorem coweight_single {r : ℕ} (l : Fin r → ℤ) (i : Fin r) :
    coweight r l (Finsupp.single (ULift.up i) 1) = l i := by
  simp [coweight]

/-- The cocharacter `l` of the torus `T`, in the coordinates of the chosen basis of its character
lattice, as a morphism `𝔾ₘ → 𝒢` presented on coordinate algebras. It is the cocharacter of the split
maximal torus of `𝒢` for the coweight `l`. On points it sends a unit `u` to the torus point
`(u ^ l i)ᵢ` (`mulEquiv_pointsHom_torusCocharacter`). -/
noncomputable def torusCocharacter (l : Fin t.rank → ℤ) :
    D.coordinateHopfAlgebra →ₐc[ℤ] ℤ[T;T⁻¹] :=
  D.splitMaximalTorus.cocharacter D.coordinateRootDatum (coweight t.rank l)

/-- The cocharacter `l` of the torus is the cocharacter of the split maximal torus of `𝒢` for the
coweight `y` whose values on the basis of the character lattice are the coordinates of `l`. -/
theorem torusCocharacter_eq_cocharacter {l : Fin t.rank → ℤ}
    {y : Module.Dual ℤ (ULift.{0} (Fin t.rank) →₀ ℤ)}
    (hy : ∀ i, y (Finsupp.single (ULift.up i) 1) = l i) :
    D.torusCocharacter l = D.splitMaximalTorus.cocharacter D.coordinateRootDatum y := by
  rw [torusCocharacter]
  congr 1
  ext i
  simpa using (coweight_single l i.down).trans (hy i.down).symm

/-- The `n`-th power `u ↦ λ(uⁿ)` of the cocharacter `l` of the torus is the cocharacter `n • l`. -/
@[simp]
theorem powCocharacter_torusCocharacter (l : Fin t.rank → ℤ) (n : ℤ) :
    (D.torusCocharacter l).powCocharacter n = D.torusCocharacter (n • l) := by
  rw [torusCocharacter, torusCocharacter, map_smul, SplitMaximalTorus.cocharacter_zsmul]

/-- The opposite `u ↦ λ(u⁻¹)` of the cocharacter `l` of the torus is the cocharacter `-l`. -/
@[simp]
theorem oppositeCocharacter_torusCocharacter (l : Fin t.rank → ℤ) :
    (D.torusCocharacter l).oppositeCocharacter = D.torusCocharacter (-l) := by
  rw [torusCocharacter, torusCocharacter, map_neg, SplitMaximalTorus.cocharacter_neg]

/-- Distinct points `l` of the cocharacter lattice give distinct cocharacters of `𝒢`. -/
theorem torusCocharacter_injective : Function.Injective D.torusCocharacter :=
  (D.splitMaximalTorus.cocharacter_injective D.coordinateRootDatum).comp (coweight _).injective

/-- The cocharacter `l` of the torus sends a unit `u` to the torus point with coordinates
`u ^ l i`. -/
@[simp]
theorem mulEquiv_pointsHom_torusCocharacter (A : Type v) [CommRing A] [Algebra ℤ A]
    (l : Fin t.rank → ℤ) (u : Aˣ) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (Cocharacter.pointsHom A (D.torusCocharacter l) u) =
        D.torusPoints A fun i ↦ u ^ l i := by
  rw [torusCocharacter, SplitMaximalTorus.cocharacter_def, BialgHom.pointsHom_cocharacter,
    mulEquiv_mapDomain_splitMaximalTorus_coordinateMap]
  congr 1
  ext i
  -- The coordinate `i` is the value at the character of the basis vector `i`.
  simpa [coweight_single] using
    congrArg Units.val (DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom
      (D.coordinateRootDatum.toLinearMap.coweightCocharacter (coweight _ l)) u
      (.ofAdd (Finsupp.single (ULift.up i) 1)))

end TauCeti.DynkinType.ChevalleyDatum
