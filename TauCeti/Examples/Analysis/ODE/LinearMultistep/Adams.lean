/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.Adams
public import TauCeti.Examples.Analysis.ODE.LinearMultistep.GStability

/-!
# Checks for the Adams methods with at most four steps

* The one-step Adams–Bashforth method is the explicit Euler method, and the one-step Adams–Moulton
  method is the trapezoidal rule.
* **The first order condition that fails.** The `k`-step Adams–Bashforth method satisfies the
  order conditions up to `k`, and its defect along `y t = t ^ (k + 1)` at `0` is `c h ^ (k + 1)`,
  where `c` is the difference of the two sides of the condition with `q = k + 1`. It is `1`, `5/2`,
  `9`, `251/6` for `k = 1, 2, 3, 4`. For the `k`-step Adams–Moulton method, with the order
  conditions up to `k + 1`, the same holds with `k + 2` in place of `k + 1`, and `c` is `-1/2`,
  `-1`, `-19/6`, `-27/2`. Divided by `(k + 1)!` and `(k + 2)!` these are the error constants of the
  methods: `1/2`, `5/12`, `3/8`, `251/720` and `-1/12`, `-1/24`, `-19/720`, `-3/160`.
* **A misprint.** The coefficient of the oldest field value in the three-step Adams–Moulton method
  is `1/24`. Süli, Example 3 c), prints `-9/24`, with the indices shifted by one. With that value
  the method is not consistent.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 3.1, Example 3 c).
-/

public section

namespace TauCeti.Examples.LinearMultistepMethod

open TauCeti TauCeti.LinearMultistepMethod

/-! ### The one-step methods -/

/-- The one-step Adams–Bashforth method is the explicit Euler method. -/
theorem adamsBashforth_one_eq_explicitEuler : adamsBashforth 1 = explicitEuler := by
  rw [adamsBashforth_one]
  exact LinearMultistepMethod.ext explicitEuler_α.symm explicitEuler_β.symm

/-- The one-step Adams–Moulton method is the trapezoidal rule. -/
theorem adamsMoulton_one_eq_trapezoid : adamsMoulton 1 = trapezoid := by
  rw [adamsMoulton_one]
  exact LinearMultistepMethod.ext trapezoid_α.symm trapezoid_β.symm

/-! ### The first order condition that fails -/

/-- For `k ≤ 4` the defect of the `k`-step Adams–Bashforth method along `y t = t ^ (k + 1)` at `0`
is `c h ^ (k + 1)` with `c = 1, 5/2, 9, 251/6`. -/
theorem defect_adamsBashforth_pow (h : ℝ) :
    (adamsBashforth 1).defect (fun t _ ↦ 2 * t) (· ^ 2) 0 h = h ^ 2 ∧
    (adamsBashforth 2).defect (fun t _ ↦ 3 * t ^ 2) (· ^ 3) 0 h = 5 / 2 * h ^ 3 ∧
    (adamsBashforth 3).defect (fun t _ ↦ 4 * t ^ 3) (· ^ 4) 0 h = 9 * h ^ 4 ∧
    (adamsBashforth 4).defect (fun t _ ↦ 5 * t ^ 4) (· ^ 5) 0 h = 251 / 6 * h ^ 5 := by
  rw [adamsBashforth_one, adamsBashforth_two, adamsBashforth_three, adamsBashforth_four]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [defect_def, Fin.sum_univ_succ] <;> ring

/-- For `k ≤ 4` the defect of the `k`-step Adams–Moulton method along `y t = t ^ (k + 2)` at `0`
is `c h ^ (k + 2)` with `c = -1/2, -1, -19/6, -27/2`. -/
theorem defect_adamsMoulton_pow (h : ℝ) :
    (adamsMoulton 1).defect (fun t _ ↦ 3 * t ^ 2) (· ^ 3) 0 h = -1 / 2 * h ^ 3 ∧
    (adamsMoulton 2).defect (fun t _ ↦ 4 * t ^ 3) (· ^ 4) 0 h = -h ^ 4 ∧
    (adamsMoulton 3).defect (fun t _ ↦ 5 * t ^ 4) (· ^ 5) 0 h = -19 / 6 * h ^ 5 ∧
    (adamsMoulton 4).defect (fun t _ ↦ 6 * t ^ 5) (· ^ 6) 0 h = -27 / 2 * h ^ 6 := by
  rw [adamsMoulton_one, adamsMoulton_two, adamsMoulton_three, adamsMoulton_four]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [defect_def, Fin.sum_univ_succ] <;> ring

/-! ### The oldest coefficient of the three-step Adams–Moulton method -/

-- With `-9/24` in place of `1/24` the field coefficients add up to `7/12`, not to `ρ'(1) = 1`.
example : ¬(⟨![0, 0, -1, 1], ![-9 / 24, -5 / 24, 19 / 24, 9 / 24]⟩ :
    TauCeti.LinearMultistepMethod 3).IsConsistent := by
  rw [isConsistent_iff, derivative_rho_eval_one, sigma_eval_one]
  norm_num [Fin.sum_univ_succ]

end TauCeti.Examples.LinearMultistepMethod
