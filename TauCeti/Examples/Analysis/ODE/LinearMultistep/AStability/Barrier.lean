/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.LinearMultistep.AStability.Barrier
public import TauCeti.Analysis.ODE.LinearMultistep.Adams
public import TauCeti.Examples.Analysis.ODE.LinearMultistep.GStability
import Mathlib.Tactic.IntervalCases

/-!
# Checks for the second Dahlquist barrier

* The barrier is attained: the trapezoidal rule is A-stable and satisfies the order conditions up to
  `2`.
* The Adams–Bashforth methods with at least one step are explicit and satisfy `ρ(1) = 0`, so they
  are not A-stable.
* Simpson's method `α = (-1, 0, 1)`, `β = (1/3, 4/3, 1/3)` satisfies the order conditions up to `4`,
  so it is not A-stable.
* `ρ(1) = 0` is needed for explicit methods: `α = (-1/2, 1)`, `β = 0` is explicit and A-stable,
  since its stability polynomial is `X - 1/2` for every `μ`.
* `ρ ≠ 0` is needed for `α k ≠ 0`: the method with `α = 0` and `β = (0, 1)` is A-stable, since its
  stability polynomial is `-μ X`. A-stability is needed: `α = (1, 0)`, `β = 0` has `ρ = 1`.
-/

public section

open Polynomial TauCeti.LinearMultistepMethod

namespace TauCeti.Examples.LinearMultistepMethod

-- The trapezoidal rule attains the barrier.
example : trapezoid.IsAStable ∧ trapezoid.OrderConditions 2 :=
  ⟨trapezoid_isAStable, trapezoid_orderConditions_two⟩

/-- The Adams–Bashforth methods with at least one step are not A-stable. -/
theorem not_isAStable_adamsBashforth {k : ℕ} (hk : 0 < k) : ¬(adamsBashforth k).IsAStable :=
  not_isAStable_of_isExplicit (adamsBashforth_isExplicit k)
    (adamsBashforth_orderConditions hk).1.rho_eval_one

/-- Simpson's method. -/
noncomputable def simpson : LinearMultistepMethod 2 := ⟨![-1, 0, 1], ![1 / 3, 4 / 3, 1 / 3]⟩

/-- The coefficients `α` of Simpson's method. -/
@[simp]
theorem simpson_α : simpson.α = ![-1, 0, 1] := (rfl)

/-- The coefficients `β` of Simpson's method. -/
@[simp]
theorem simpson_β : simpson.β = ![1 / 3, 4 / 3, 1 / 3] := (rfl)

/-- Simpson's method satisfies the order conditions up to `4`. -/
theorem simpson_orderConditions_four : simpson.OrderConditions 4 := by
  refine simpson.orderConditions_iff.2 fun q hq ↦ ?_
  interval_cases q <;> norm_num [Fin.sum_univ_succ]

/-- Simpson's method is not A-stable. -/
theorem not_isAStable_simpson : ¬simpson.IsAStable := fun h ↦
  not_orderConditions_three_of_isAStable h (simpson_orderConditions_four.mono (by norm_num))

/-- An explicit method with `ρ(1) = 1/2` and the stability polynomial `X - 1/2`. -/
noncomputable def dampedStep : LinearMultistepMethod 1 := ⟨![-1 / 2, 1], 0⟩

/-- An explicit method with `ρ(1) ≠ 0` can be A-stable. -/
theorem isExplicit_and_isAStable_dampedStep : dampedStep.IsExplicit ∧ dampedStep.IsAStable := by
  refine ⟨dampedStep.isExplicit_iff.2 rfl, dampedStep.isAStable_iff.2 fun μ _ ↦
    dampedStep.mem_stabilityRegion_iff.2 ⟨by simp [dampedStep], fun z hz ↦ ?_⟩⟩
  have hz' : z = 1 / 2 := by
    simp [aeval_rho, aeval_sigma, dampedStep, Fin.sum_univ_two] at hz
    linear_combination hz
  norm_num [hz']

/-- The method with `ρ = 0` and `σ = X`. -/
def fieldOnly : LinearMultistepMethod 1 := ⟨0, ![0, 1]⟩

/-- The method `fieldOnly`, with `ρ = 0` and `σ = X`, is A-stable although its newest state
coefficient vanishes. So `ρ ≠ 0` is needed in `IsAStable.α_last_ne_zero`. -/
theorem isAStable_fieldOnly : fieldOnly.IsAStable ∧ fieldOnly.α (Fin.last 1) = 0 := by
  refine ⟨fieldOnly.isAStable_iff.2 fun μ hμ ↦ ?_, rfl⟩
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  refine fieldOnly.mem_stabilityRegion_iff.2 ⟨by simpa [fieldOnly] using hμ₀, fun z hz ↦ ?_⟩
  have hz' : z = 0 := by
    simpa [aeval_rho, aeval_sigma, fieldOnly, Fin.sum_univ_two, hμ₀] using hz
  simp [hz']

/-- A method that is not A-stable can have `ρ ≠ 0` and `α k = 0`. -/
example : (⟨![1, 0], 0⟩ : LinearMultistepMethod 1).rho ≠ 0 ∧
    (⟨![1, 0], 0⟩ : LinearMultistepMethod 1).α (Fin.last 1) = 0 := by
  refine ⟨fun h ↦ ?_, rfl⟩
  have h₁ := congrArg (eval 1) h
  simp [Fin.sum_univ_two] at h₁

end TauCeti.Examples.LinearMultistepMethod
