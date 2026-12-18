/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.Units.WeightIntegral
public import TauCeti.Topology.Algebra.Group.FiniteOrder
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Uniqueness of interpolation at finite-order weights

A bounded measure on the units of the p-adic integers is determined by its integrals
against finite-order weights with values in a field containing all roots of unity.
In particular, an integral measure defining a p-adic L-function is uniquely determined
by its values at finite-order weights over the completed algebraic closure, including
at the prime two.

See J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
§3, especially Remark 3.47 on weight space.
-/

public section

open AbstractMeasure
open scoped AbstractMeasure

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- Agreement of the measure pairings on finite-order weights determines a field-valued
measure on the p-adic units. -/
theorem eq_of_measurePairing_eq_on_isOfFinOrder {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] [CharZero K]
    (hK : ∀ n : ℕ, [NeZero n] → HasEnoughRootsOfUnity K n) {μ ν : D(ℤ_[p]ˣ, K)}
    (h : ∀ κ : WeightSpace p K, IsOfFinOrder κ → measurePairing K μ κ = measurePairing K ν κ) :
    μ = ν := by
  apply toCLMEquiv.injective
  apply ContinuousLinearMap.ext_on_isOfFinOrder hK
  intro κ hκ
  have htest : κ.toUnitsValContinuousMap = (WeightSpace.weightTest κ).toContinuousMap :=
    ContinuousMap.ext fun x ↦ (κ.toUnitsValContinuousMap_apply x).trans
      (WeightSpace.weightTest_apply κ x).symm
  simpa only [coe_toCLMEquiv, htest, measurePairing_apply] using h κ hκ

/-- Integral measures on the p-adic units are determined by their specialisations
at finite-order weights over a complete ultrametric normed field over ℚ_p containing all roots
of unity, such as ℂ_p. -/
theorem eq_of_measureFun_eq_on_isOfFinOrder {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
    (hK : ∀ n : ℕ, [NeZero n] → HasEnoughRootsOfUnity K n) {μ ν : D(ℤ_[p]ˣ, ℤ_[p])}
    (h : ∀ κ : WeightSpace p K, IsOfFinOrder κ → measureFun K μ κ = measureFun K ν κ) :
    μ = ν := by
  apply extendCoefficients_injective (padicIntAlgebraMap p K)
    (norm_padicIntAlgebraMap_le_one norm_one.le) padicIntAlgebraMap_injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  apply eq_of_measurePairing_eq_on_isOfFinOrder hK
  simpa only [measurePairing_extendCoefficients] using h

example {μ ν : D(ℤ_[p]ˣ, ℤ_[p])}
    (h : ∀ κ : WeightSpace p ℂ_[p], IsOfFinOrder κ →
      measureFun ℂ_[p] μ κ = measureFun ℂ_[p] ν κ) : μ = ν :=
  eq_of_measureFun_eq_on_isOfFinOrder (fun _ _ ↦ inferInstance) h

end TauCeti
