/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Joining
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Basic

/-!
# Worked example: two self-joinings of the fair bit

For any action on `Bool` preserving the fair bit, the product `fairBit.prod fairBit` and the
diagonal measure, the graph joining of the identity, are both self-joinings of the fair bit, and
they differ: the product gives the cell `{(true, false)}` mass `1/4`, the diagonal gives it mass
`0`. So the marginals do not determine a joining.
-/

public section

open MeasureTheory TauCeti TauCeti.MeasureEntropyExamples

namespace TauCeti.JoiningExamples

variable {M : Type*} [SMul M Bool] [MeasurableConstSMul M Bool]
  [SMulInvariantMeasure M Bool fairBit]

/-- **Check.** The product and the diagonal are distinct self-joinings of the fair bit. -/
example : IsJoiningSMul M fairBit fairBit (fairBit.prod fairBit) ∧
    IsJoiningSMul M fairBit fairBit fairBit.diagonalCoupling ∧
    fairBit.prod fairBit ≠ fairBit.diagonalCoupling := by
  refine ⟨.prod, ?_, fun h ↦ ?_⟩
  · rw [← fairBit.measurePreserving_diagonal.map_eq]
    exact graphPlan_def id fairBit ▸ .graphPlan (M := M) (.id _)
  have hprod : fairBit.prod fairBit {(true, false)} = 2⁻¹ * 2⁻¹ := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, fairBit_singleton, fairBit_singleton]
  have hdiag : fairBit.diagonalCoupling {(true, false)} = 0 := by
    rw [Measure.diagonalCoupling_apply _ (Set.toFinite _).measurableSet]
    simp
  rw [h, hdiag] at hprod
  simp at hprod

end TauCeti.JoiningExamples
