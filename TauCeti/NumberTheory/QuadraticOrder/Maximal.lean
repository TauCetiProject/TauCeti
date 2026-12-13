/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
public import TauCeti.NumberTheory.QuadraticOrder.Field

/-!
# Invertible fractional ideals of a maximal quadratic order

At fundamental discriminant, the defining quadratic order is maximal, so its invertible
fractional ideals identify with those of the ring of integers without changing their elements.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.QuadraticOrder

variable {D : ℤ} {hD : D % 4 = 0 ∨ D % 4 = 1} [Fact (¬ IsSquare D)]

/-- The invertible fractional ideals of a fundamental-discriminant order are the invertible
fractional ideals of the ring of integers of its quadratic field. -/
def fractionalIdealUnitsEquivOfIsFundamentalDiscr (hfund : Int.IsFundamentalDiscr D) :
    (numberFieldOrder D hD).invertibleProperFractionalIdeals ≃*
      (FractionalIdeal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))⁰ (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ :=
  ((numberFieldOrder_eq_maximal_iff D hD).mpr hfund).symm ▸ maximalOrderUnitsEquiv _

/-- Transport to the ring of integers preserves membership as a subset of the quadratic field. -/
@[simp] theorem mem_fractionalIdealUnitsEquivOfIsFundamentalDiscr (hfund : Int.IsFundamentalDiscr D)
    {I : (numberFieldOrder D hD).invertibleProperFractionalIdeals}
    {x : QuadraticAlgebra ℚ (D : ℚ) 0} :
    x ∈ (↑(fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund I) :
      FractionalIdeal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) ↔
    x ∈ I.val := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let H := fun O : NumberFieldOrder K ↦ O.invertibleProperFractionalIdeals
  have h (O : NumberFieldOrder K) (e : O = maximalNumberFieldOrder K) (J : H O) :
      x ∈ ((e.symm ▸ maximalOrderUnitsEquiv K : H O ≃* (FractionalIdeal (𝓞 K)⁰ K)ˣ) J).val ↔
        x ∈ J.val := by
    subst O
    rw [coe_maximalOrderUnitsEquiv]
    exact mem_maximalOrderFractionalIdealEquiv (K := K)
  exact h _ ((numberFieldOrder_eq_maximal_iff D hD).mpr hfund) I

end TauCeti.QuadraticOrder
