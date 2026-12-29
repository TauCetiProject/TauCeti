/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.Singular.ChangeUniverse
import TauCeti.AlgebraicTopology.Singular.Coefficients.BaseChange
import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift

/-!
# Betti numbers under extension of the field and change of universe

Let `K` be an extension of a field `k`. By flat base change `Hⱼ(X; K) ≅ K ⊗[k] Hⱼ(X; k)`
(`TopCat.singularHomologyBaseChangeEquiv`), so the Betti numbers of a space over `K` are those over
`k` (`TauCeti.bettiNumber_eq_of_algebra`), and one homology is finite-dimensional when the other
is; the latter holds for finite generation over any faithfully flat extension of commutative rings
(`TauCeti.finite_singularHomology_iff_of_algebra`). So the Betti numbers over a field of
characteristic zero are the rational ones.

Homology and Betti numbers are formed with the space and the field in one universe. This file also
compares different universes: for a space `X : Type` homeomorphic to `Y : Type u`, and a field
`K : Type u` of characteristic zero, `bⱼ(Y; K) = bⱼ(X; ℚ)`
(`TauCeti.bettiNumber_eq_bettiNumber_rat_of_homeomorph`). So a statement on the Betti numbers over
fields of characteristic zero that has been proved for spaces in `Type` holds for all spaces
homeomorphic to one in `Type`, such as compact manifolds in any universe.

## Main results

* `TauCeti.bettiNumber_eq_of_algebra`, `TauCeti.finite_singularHomology_iff_of_algebra`: extension
  of the coefficients.
* `TauCeti.bettiNumber_uLift_eq_of_homeomorph`,
  `TauCeti.finite_singularHomology_uLift_iff_of_homeomorph`: change of universe.
* `TauCeti.bettiNumber_eq_bettiNumber_rat_of_homeomorph`,
  `TauCeti.finite_singularHomology_iff_rat_of_homeomorph`: reduction to rational coefficients and
  spaces in `Type`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A.
-/

public section

open CategoryTheory AlgebraicTopology Module

universe v u

namespace TauCeti

section Algebra

variable (k K : Type u) (X : Type u) [TopologicalSpace X] (j : ℕ)

/-- **Betti numbers are invariant under field extension**: `bⱼ(X; K) = bⱼ(X; k)` for an extension
`K` of the field `k`. Both sides are zero when the homology is infinite-dimensional. -/
theorem bettiNumber_eq_of_algebra [Field k] [Field K] [Algebra k K] :
    bettiNumber K X j = bettiNumber k X j := by
  rw [bettiNumber_def, bettiNumber_def,
    ← (TopCat.singularHomologyBaseChangeEquiv k K (TopCat.of X) j).finrank_eq,
    Module.finrank_baseChange]

/-- For a faithfully flat extension `K` of the commutative ring `k`, such as an extension of fields,
the homology `Hⱼ(X; K)` is finitely generated exactly when `Hⱼ(X; k)` is. -/
theorem finite_singularHomology_iff_of_algebra [CommRing k] [CommRing K] [Algebra k K]
    [Module.FaithfullyFlat k K] :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) j).obj (ModuleCat.of K K)).obj
        (TopCat.of X)) ↔
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) := by
  rw [← Module.Finite.equiv_iff (TopCat.singularHomologyBaseChangeEquiv k K (TopCat.of X) j)]
  exact ⟨fun _ ↦ .of_finite_tensorProduct_of_faithfullyFlat K, fun _ ↦ inferInstance⟩

end Algebra

section Universe

variable (R : Type v) [Ring R] {X : Type v} {Y : Type (max v u)} [TopologicalSpace X]
  [TopologicalSpace Y] (e : X ≃ₜ Y) (j : ℕ)

include e

/-- **Betti numbers do not depend on the universe.** For a space `X` in the universe of the ring
`R`, homeomorphic to a space `Y` in a larger universe, the Betti numbers of `Y` over `ULift R` are
those of `X` over `R`. -/
theorem bettiNumber_uLift_eq_of_homeomorph :
    bettiNumber (ULift.{u} R) Y j = bettiNumber R X j := by
  rw [← finrank_singularHomology_uLift_eq_bettiNumber_uLift, bettiNumber_def]
  exact (TopCat.singularHomologyEquivULiftOfHomeomorph.{v, u} R (.of R R) e j).finrank_eq.symm

/-- For a space `X` in the universe of the ring `R`, homeomorphic to a space `Y` in a larger
universe, `Hⱼ(Y; ULift R)` is finitely generated exactly when `Hⱼ(X; R)` is. -/
theorem finite_singularHomology_uLift_iff_of_homeomorph :
    Module.Finite (ULift.{u} R) (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R))
        j).obj (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj (TopCat.of Y)) ↔
      Module.Finite R (((singularHomologyFunctor (ModuleCat.{v} R) j).obj (ModuleCat.of R R)).obj
        (TopCat.of X)) := by
  rw [Module.Finite.equiv_iff
    (TopCat.singularHomologyEquivULiftOfHomeomorph.{v, u} R (.of R R) e j)]
  -- The homology with coefficients `(ModuleCat.uliftFunctor R).obj R` is by definition that with
  -- coefficients `ModuleCat.of R (ULift R)`, and that is the homology over `ULift R` with its
  -- scalars restricted to `R`.
  exact (RingHom.finite_restrictScalars_iff _ ULift.up_surjective _).symm.trans
    (Module.Finite.equiv_iff ((TopCat.of Y).singularHomologyUliftIso R j).toLinearEquiv).symm

end Universe

section CharZero

variable (K : Type u) [Field K] [CharZero K] {X : Type} {Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] (e : X ≃ₜ Y) (j : ℕ)

include e

/-- **Betti numbers over a field of characteristic zero are rational Betti numbers**, also across
universes: for a space `X : Type` homeomorphic to `Y : Type u` and a field `K : Type u` of
characteristic zero, `bⱼ(Y; K) = bⱼ(X; ℚ)`. -/
theorem bettiNumber_eq_bettiNumber_rat_of_homeomorph : bettiNumber K Y j = bettiNumber ℚ X j :=
  let _ : Algebra (ULift.{u} ℚ) K := ((algebraMap ℚ K).comp ULift.ringEquiv.toRingHom).toAlgebra
  (bettiNumber_eq_of_algebra (ULift.{u} ℚ) K Y j).trans
    (bettiNumber_uLift_eq_of_homeomorph.{0, u} ℚ e j)

/-- For a space `X : Type` homeomorphic to `Y : Type u` and a field `K : Type u` of characteristic
zero, `Hⱼ(Y; K)` is finite-dimensional exactly when `Hⱼ(X; ℚ)` is. -/
theorem finite_singularHomology_iff_rat_of_homeomorph :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) j).obj (ModuleCat.of K K)).obj
        (TopCat.of Y)) ↔
      Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) :=
  let _ : Algebra (ULift.{u} ℚ) K := ((algebraMap ℚ K).comp ULift.ringEquiv.toRingHom).toAlgebra
  (finite_singularHomology_iff_of_algebra (ULift.{u} ℚ) K Y j).trans
    (finite_singularHomology_uLift_iff_of_homeomorph.{0, u} ℚ e j)

end CharZero

end TauCeti
