/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.FirstBarrier
public import TauCeti.Examples.Analysis.ODE.LinearMultistep.GStability
import Mathlib.Tactic.NormNum.BigOperators

/-!
# Checks for Dahlquist's first barrier

* **The bound is attained.** The trapezoidal rule has `k = 1` and order `2`, and Simpson's method
  has `k = 2` and order `4`; both satisfy the root condition.
* **Two-step methods.** For every `l` there is exactly one method with `ρ = (X - 1) (X - l)` and
  order at least `3`. Its order is at least `4` only for `l = -1`, where it is Simpson's method.
* **`α_k ≠ 0` is needed.** A method with `k = 3`, `α₃ = 0` and order `5 = k + 2` satisfies the root
  condition.
* **The root condition is needed.** The three-step method of Süli, Section 3.2, Example 4 c), has
  order `6 = k + 3`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 3.2, Example 4, and Section 3.5, Theorem 12 and Example 5.
-/

public section

namespace TauCeti.Examples.LinearMultistepMethod

open Polynomial TauCeti TauCeti.LinearMultistepMethod

/-- Simpson's method, `y_{n+2} - y_n = h (f_n + 4 f_{n+1} + f_{n+2}) / 3`. -/
noncomputable def simpson : TauCeti.LinearMultistepMethod 2 :=
  ⟨![-1, 0, 1], ![1 / 3, 4 / 3, 1 / 3]⟩

/-- The coefficients `α` of Simpson's method. -/
@[simp]
theorem simpson_α : simpson.α = ![-1, 0, 1] := (rfl)

/-- The coefficients `β` of Simpson's method. -/
@[simp]
theorem simpson_β : simpson.β = ![1 / 3, 4 / 3, 1 / 3] := (rfl)

/-- A three-step method with `α₃ = 0`. -/
noncomputable def vanishingLeadingCoeff : TauCeti.LinearMultistepMethod 3 :=
  ⟨![-33, -24, 57, 0], ![10, 57, 24, -1]⟩

/-- The coefficients `α` of the method with `α₃ = 0`. -/
@[simp]
theorem vanishingLeadingCoeff_α : vanishingLeadingCoeff.α = ![-33, -24, 57, 0] := (rfl)

/-- The coefficients `β` of the method with `α₃ = 0`. -/
@[simp]
theorem vanishingLeadingCoeff_β : vanishingLeadingCoeff.β = ![10, 57, 24, -1] := (rfl)

/-- The three-step method of Süli, Example 4 c). -/
noncomputable def threeStep : TauCeti.LinearMultistepMethod 3 :=
  ⟨![-11, -27, 27, 11], ![3, 27, 27, 3]⟩

/-- The coefficients `α` of the three-step method. -/
@[simp]
theorem threeStep_α : threeStep.α = ![-11, -27, 27, 11] := (rfl)

/-- The coefficients `β` of the three-step method. -/
@[simp]
theorem threeStep_β : threeStep.β = ![3, 27, 27, 3] := (rfl)

/-! ### The bound is attained -/

/-- **Check: the trapezoidal rule** has order `k + 1 = 2`. -/
theorem orderConditions_trapezoid : trapezoid.OrderConditions 2 := by
  refine (orderConditions_iff _).2 fun q hq ↦ ?_
  interval_cases q <;> norm_num [Fin.sum_univ_succ]

/-- **Check: the trapezoidal rule** satisfies the root condition. -/
theorem rootCondition_trapezoid : trapezoid.RootCondition := by
  refine (rootCondition_iff _).2 fun z hz ↦ ?_
  have h₁ : z = 1 := by
    simp only [aeval_rho, trapezoid_α, Fin.sum_univ_succ] at hz
    simp at hz
    linear_combination hz
  subst h₁
  refine ⟨norm_one.le, fun _ ↦ (rootMultiplicity_rho_map_eq_one_iff hz).2 ?_⟩
  simp [aeval_derivative_rho, Fin.sum_univ_succ]

/-- **Check: Simpson's method** has order `k + 2 = 4`. -/
theorem orderConditions_simpson : simpson.OrderConditions 4 := by
  refine (orderConditions_iff _).2 fun q hq ↦ ?_
  interval_cases q <;> norm_num [Fin.sum_univ_succ]

/-- **Check: Simpson's method** satisfies the root condition. -/
theorem rootCondition_simpson : simpson.RootCondition := by
  refine (rootCondition_iff _).2 fun z hz ↦ ?_
  have h₁ : z ^ 2 = 1 := by
    simp only [aeval_rho, simpson_α, Fin.sum_univ_succ] at hz
    simp at hz
    linear_combination hz
  have hnorm := Complex.norm_eq_one_of_pow_eq_one h₁ two_ne_zero
  refine ⟨hnorm.le, fun _ ↦ (rootMultiplicity_rho_map_eq_one_iff hz).2 ?_⟩
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.1 (hnorm.trans_ne one_ne_zero)
  simpa [aeval_derivative_rho, Fin.sum_univ_succ] using hz₀

/-! ### Two-step methods -/

/-- **Check: two-step methods.** A method with `ρ = (X - 1) (X - l)` has order at least `3` for
exactly one choice of `β`. -/
theorem orderConditions_three_iff (l : ℝ) (β : Fin 3 → ℝ) :
    (⟨![l, -(1 + l), 1], β⟩ : TauCeti.LinearMultistepMethod 2).OrderConditions 3 ↔
      β = ![-(5 * l + 1) / 12, 2 * (1 - l) / 3, (l + 5) / 12] := by
  rw [orderConditions_iff]
  constructor
  · intro h
    have h₁ := h 1 (by norm_num)
    have h₂ := h 2 (by norm_num)
    have h₃ := h 3 le_rfl
    simp [Fin.sum_univ_succ] at h₁ h₂ h₃
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl q hq
    interval_cases q <;> simp [Fin.sum_univ_succ] <;> ring

/-- **Check: two-step methods.** The method with `ρ = (X - 1) (X - l)` and order at least `3` has
order at least `4` if and only if `l = -1`. -/
theorem orderConditions_four_iff (l : ℝ) :
    (⟨![l, -(1 + l), 1], ![-(5 * l + 1) / 12, 2 * (1 - l) / 3, (l + 5) / 12]⟩ :
      TauCeti.LinearMultistepMethod 2).OrderConditions 4 ↔ l = -1 := by
  constructor
  · intro h
    have h₄ := (orderConditions_iff _).1 h 4 le_rfl
    simp [Fin.sum_univ_succ] at h₄
    linarith
  · rintro rfl
    convert orderConditions_simpson using 1
    norm_num [simpson]

/-! ### `α_k ≠ 0` is needed -/

/-- **Check: `α_k ≠ 0` is needed.** The method `vanishingLeadingCoeff` has `k = 3`, `α₃ = 0`
and order `k + 2`. -/
theorem orderConditions_vanishingLeadingCoeff : vanishingLeadingCoeff.OrderConditions 5 := by
  refine (orderConditions_iff _).2 fun q hq ↦ ?_
  interval_cases q <;> norm_num [Fin.sum_univ_succ]

/-- **Check: `α_k ≠ 0` is needed.** The method `vanishingLeadingCoeff` satisfies the root
condition: the roots of `ρ` are `1` and `-11 / 19`. -/
theorem rootCondition_vanishingLeadingCoeff : vanishingLeadingCoeff.RootCondition := by
  refine (rootCondition_iff _).2 fun z hz ↦ ?_
  have h₁ : (z - 1) * (19 * z + 11) = 0 := by
    simp only [aeval_rho, vanishingLeadingCoeff_α, Fin.sum_univ_succ] at hz
    simp at hz
    linear_combination hz / 3
  rcases mul_eq_zero.1 h₁ with h | h
  · obtain rfl := sub_eq_zero.1 h
    refine ⟨norm_one.le, fun _ ↦ (rootMultiplicity_rho_map_eq_one_iff hz).2 ?_⟩
    norm_num [aeval_derivative_rho, Fin.sum_univ_succ]
  · have hz' : z = ((-(11 / 19) : ℝ) : ℂ) := by
      push_cast
      linear_combination h / 19
    have hnorm : ‖z‖ = 11 / 19 := by
      rw [hz', Complex.norm_real]
      norm_num
    exact ⟨by rw [hnorm]; norm_num, fun h1 ↦ absurd (hnorm.symm.trans h1) (by norm_num)⟩

/-! ### The root condition is needed -/

/-- **Check: the root condition is needed.** The method `threeStep` has `k = 3`, `α₃ ≠ 0` and order
`k + 3`. -/
theorem orderConditions_threeStep : threeStep.OrderConditions 6 := by
  refine (orderConditions_iff _).2 fun q hq ↦ ?_
  interval_cases q <;> norm_num [Fin.sum_univ_succ]

-- So it does not satisfy the root condition.
example : ¬ threeStep.RootCondition := fun h ↦
  (not_orderConditions_of_rootCondition (by simp) h).1 orderConditions_threeStep

end TauCeti.Examples.LinearMultistepMethod
