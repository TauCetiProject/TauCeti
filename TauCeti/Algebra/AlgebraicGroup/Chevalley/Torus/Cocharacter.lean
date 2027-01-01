/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter

/-!
# Cocharacters of the torus of a Chevalley datum

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ` and torus `T`. This file presents the
cocharacters of `T` on coordinate algebras, as morphisms `𝔾ₘ → 𝒢`, in the coordinates of the chosen
basis of the character lattice. So the theory of cocharacters of affine groups applies to them.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.torusCocharacter`: a cocharacter of the torus, as a morphism
  `𝔾ₘ → 𝒢` of group schemes over `ℤ`, on coordinate algebras.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_pointsHom_torusCocharacter`: its value at a unit `u`
  is the torus point with coordinates `u ^ l i`.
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

/-- The cocharacter `l` of the torus `T`, in the coordinates of the chosen basis of its character
lattice, as a morphism `𝔾ₘ → 𝒢` presented on coordinate algebras. On points it sends a unit `u` to
the torus point `(u ^ l i)ᵢ` (`mulEquiv_pointsHom_torusCocharacter`). -/
noncomputable def torusCocharacter (l : Fin t.rank → ℤ) :
    D.coordinateHopfAlgebra →ₐc[ℤ] ℤ[T;T⁻¹] :=
  D.torusCoordinateMap.hom.cocharacter
    (freeAbelianCharEquiv.symm fun i ↦ Multiplicative.ofAdd (l i))

/-- The cocharacter `l` of the torus is the cocharacter of the diagonalizable group `T`, composed
with the inclusion of `T`. -/
theorem torusCocharacter_def (l : Fin t.rank → ℤ) :
    D.torusCocharacter l = D.torusCoordinateMap.hom.cocharacter
      (freeAbelianCharEquiv.symm fun i ↦ Multiplicative.ofAdd (l i)) :=
  (rfl)

/-- The `n`-th power `u ↦ λ(uⁿ)` of the cocharacter `l` of the torus is the cocharacter `n • l`. -/
@[simp]
theorem powCocharacter_torusCocharacter (l : Fin t.rank → ℤ) (n : ℤ) :
    (D.torusCocharacter l).powCocharacter n = D.torusCocharacter (n • l) := by
  rw [torusCocharacter_def, torusCocharacter_def, ← BialgHom.cocharacter_pow, ← map_zpow]
  refine congrArg _ (congrArg _ (funext fun i ↦ ?_))
  rw [Pi.pow_apply, Pi.smul_apply, ofAdd_zsmul]

/-- The opposite `u ↦ λ(u⁻¹)` of the cocharacter `l` of the torus is the cocharacter `-l`. -/
@[simp]
theorem oppositeCocharacter_torusCocharacter (l : Fin t.rank → ℤ) :
    (D.torusCocharacter l).oppositeCocharacter = D.torusCocharacter (-l) := by
  rw [← BialgHom.powCocharacter_neg_one, powCocharacter_torusCocharacter, neg_one_smul]

/-- Distinct points `l` of the cocharacter lattice give distinct cocharacters of `𝒢`. -/
theorem torusCocharacter_injective : Function.Injective D.torusCocharacter := fun l l' h ↦ by
  rw [torusCocharacter_def, torusCocharacter_def] at h
  have h' := freeAbelianCharEquiv.symm.injective
    (BialgHom.cocharacter_injective D.torusCoordinateMap_surjective h)
  exact funext fun i ↦ Multiplicative.ofAdd.injective (congrFun h' i)

/-- The cocharacter `l` of the torus sends a unit `u` to the torus point with coordinates
`u ^ l i`. -/
@[simp]
theorem mulEquiv_pointsHom_torusCocharacter (A : Type v) [CommRing A] [Algebra ℤ A]
    (l : Fin t.rank → ℤ) (u : Aˣ) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (Cocharacter.pointsHom A (D.torusCocharacter l) u) =
        D.torusPoints A fun i ↦ u ^ l i := by
  rw [torusCocharacter, BialgHom.pointsHom_cocharacter]
  refine (D.mulEquiv_mapDomain_torusCoordinateMap A _).trans (congrArg _ (funext fun i ↦ ?_))
  rw [SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom,
    DiagonalizableGroup.pairing_def]
  simp

end TauCeti.DynkinType.ChevalleyDatum
