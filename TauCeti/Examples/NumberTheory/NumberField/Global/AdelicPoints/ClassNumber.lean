/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.GeneralLinear
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The class number of `GLₙ` over a number field

The general statements on the class set of `GLₙ` over the fraction field of a Dedekind domain apply
to the ring of integers of a number field `F`.

* The class set of `GLₙ` is finite at every open level.
* At the level `GLₙ(Ô)`, for `n ≥ 1`, it has as many elements as the class number of `F`. Over `ℚ`,
  with the Dedekind domain `ℤ`, it has one element.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti TauCeti.AdelicPoints

namespace TauCeti.ClassNumberExample

/-- Over a number field, the class set of `GLₙ` is finite at every open level. -/
theorem finite_classSet (F : Type*) [Field F] [NumberField F] (n : ℕ)
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F (GeneralLinear.coordinateHopfAlgebra F n))}
    (hU : IsOpen
      (U : Set (FiniteAdelicPoints (𝓞 F) F (GeneralLinear.coordinateHopfAlgebra F n)))) :
    Finite (ClassSet U) :=
  finite_classSet_generalLinear hU

/-- Over a number field `F`, the class set of `GLₙ` at the level `GLₙ(Ô)` has as many elements as
the class number of `F`, for `n ≥ 1`. -/
theorem card_classSet (F : Type*) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    Nat.card (ClassSet ((integralGL F (Fin n) (R := 𝓞 F)).range.comap
      (GeneralLinear.pointsMulEquiv (R := F) (A := FiniteAdeleRing (𝓞 F) F) n :
        FiniteAdelicPoints (𝓞 F) F (GeneralLinear.coordinateHopfAlgebra F n) →* _))) =
        classNumber F := by
  rw [Nat.card_congr (classSetGeneralLinearEquiv (𝓞 F) F n), classNumber, Nat.card_eq_fintype_card]

/-- Over `ℚ`, the class set of `GLₙ` at the level `GLₙ(ℤ̂)` has one element, for `n ≥ 1`. -/
theorem card_classSet_rat (n : ℕ) [NeZero n] :
    Nat.card (ClassSet ((integralGL ℚ (Fin n) (R := ℤ)).range.comap
      (GeneralLinear.pointsMulEquiv (R := ℚ) (A := FiniteAdeleRing ℤ ℚ) n :
        FiniteAdelicPoints ℤ ℚ (GeneralLinear.coordinateHopfAlgebra ℚ n) →* _))) = 1 := by
  rw [Nat.card_congr (classSetGeneralLinearEquiv ℤ ℚ n), Nat.card_unique]

end TauCeti.ClassNumberExample
