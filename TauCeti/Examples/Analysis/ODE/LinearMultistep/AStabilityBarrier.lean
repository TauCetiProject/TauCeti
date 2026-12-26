/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.LinearMultistep.AStabilityBarrier
public import TauCeti.Examples.Analysis.ODE.LinearMultistep.GStability
import Mathlib.Tactic.IntervalCases

/-!
# Checks for the second Dahlquist barrier

* The trapezoidal rule is A-stable and satisfies the order conditions up to `2`, so the barrier is
  attained.
* The two-step Adams–Bashforth method `α = (0, -1, 1)`, `β = (-1/2, 3/2, 0)` is explicit and
  consistent, so it is not A-stable.
* Simpson's method `α = (-1, 0, 1)`, `β = (1/3, 4/3, 1/3)` satisfies the order conditions up to `3`,
  so it is not A-stable.
* Consistency is needed for explicit methods: `α = (-1/2, 1)`, `β = 0` is explicit and A-stable,
  since its stability polynomial is `X - 1/2` for every `μ`.
* `ρ ≠ 0` is needed for `α k ≠ 0`: the method with `α = 0` and `β = (0, 1)` is A-stable, since its
  stability polynomial is `-μ X`.
-/

public section

open Polynomial TauCeti.LinearMultistepMethod

namespace TauCeti.Examples.LinearMultistepMethod

/-- The trapezoidal rule has order `2` and is A-stable. -/
theorem trapezoid_orderConditions_and_isAStable :
    trapezoid.OrderConditions 2 ∧ trapezoid.IsAStable :=
  ⟨trapezoid_orderConditions_two, trapezoid_isAStable⟩

/-- The two-step Adams–Bashforth method. -/
noncomputable def adamsBashforthTwo : LinearMultistepMethod 2 := ⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩

/-- The two-step Adams–Bashforth method is not A-stable. -/
theorem not_isAStable_adamsBashforthTwo : ¬adamsBashforthTwo.IsAStable := by
  refine not_isAStable_of_isExplicit (adamsBashforthTwo.isExplicit_iff.2 rfl)
    (adamsBashforthTwo.isConsistent_iff.2 ?_)
  norm_num [adamsBashforthTwo, Fin.sum_univ_succ]

/-- Simpson's method. -/
noncomputable def simpson : LinearMultistepMethod 2 := ⟨![-1, 0, 1], ![1 / 3, 4 / 3, 1 / 3]⟩

/-- Simpson's method is not A-stable. -/
theorem not_isAStable_simpson : ¬simpson.IsAStable := fun h ↦ by
  refine not_orderConditions_three_of_isAStable h (simpson.orderConditions_iff.2 fun q hq ↦ ?_)
  interval_cases q <;> norm_num [simpson, Fin.sum_univ_succ]

/-- An explicit method that is not consistent and has the stability polynomial `X - 1/2`. -/
noncomputable def dampedStep : LinearMultistepMethod 1 := ⟨![-1 / 2, 1], 0⟩

/-- An explicit method that is not consistent can be A-stable. -/
theorem isExplicit_and_isAStable_dampedStep : dampedStep.IsExplicit ∧ dampedStep.IsAStable := by
  refine ⟨dampedStep.isExplicit_iff.2 rfl, dampedStep.isAStable_iff.2 fun μ _ ↦
    dampedStep.mem_stabilityRegion_iff.2 ⟨by simp [dampedStep], fun z hz ↦ ?_⟩⟩
  have hz' : z = 1 / 2 := by
    simp [aeval_rho, aeval_sigma, dampedStep, Fin.sum_univ_two] at hz
    linear_combination hz
  norm_num [hz']

/-- The method with `ρ = 0` and `σ = X`. -/
def fieldOnly : LinearMultistepMethod 1 := ⟨0, ![0, 1]⟩

/-- An A-stable method with `ρ = 0` has a vanishing newest state coefficient. -/
theorem isAStable_fieldOnly : fieldOnly.IsAStable ∧ fieldOnly.α (Fin.last 1) = 0 := by
  refine ⟨fieldOnly.isAStable_iff.2 fun μ hμ ↦ ?_, rfl⟩
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  refine fieldOnly.mem_stabilityRegion_iff.2 ⟨by simpa [fieldOnly] using hμ₀, fun z hz ↦ ?_⟩
  have hz' : z = 0 := by
    simpa [aeval_rho, aeval_sigma, fieldOnly, Fin.sum_univ_two, hμ₀] using hz
  simp [hz']

end TauCeti.Examples.LinearMultistepMethod
