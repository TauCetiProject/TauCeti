/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.NewtonSchulz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Checks for the cubic and quintic Newton–Schulz maps

These checks pin down the conventions of `TauCeti.oddScalar`, `TauCeti.cubicCoeffs` and
`TauCeti.quinticCoeffs`, and show where the convergence statements stop.

* The cubic map sends `1/2` to `11/16`, and its error recursion `e' = e² (3 - e) / 2` agrees with
  the map at `e = 2/5`.
* The cubic orbit from `√3` is `√3, 0, 0, …`, so `(0, √3)` is the largest interval of the form
  `(0, r)` on which the cubic orbits converge to `1`.
* A real root `s ≈ 2.196` of `s³ - 3s - 4` lies above `√3`, yet its orbit is `s, -2, 1, 1, …`:
  convergence on `(0, √3)` does not describe the orbits above `√3`.
* The defect `1 - q(t)` of the quintic map at `t = 3/10, 7/10, 13/10` takes the same values from
  its definition and from its factorization; the last one is negative.
* `q(1) = 1` and `q'(1) = 0`, and the cofactor `(3t² + 9t + 8)/8` of the quintic defect has
  greatest value `5/2` on `[0, 1]`, so the constant `5/2` in `1 - q(t) ≤ (5/2) (1 - t)³` cannot
  be lowered.
-/

public section

open Set

namespace TauCeti

/-- The cubic Newton–Schulz map sends `1/2` to `11/16`. -/
example : oddScalar cubicCoeffs (1 / 2) = 11 / 16 := by
  norm_num

/-- At the error `e = 2/5`, that is at `t = 3/5`, the cubic error recursion and the cubic map both
give the new error `0.208`. -/
example : 1 - oddScalar cubicCoeffs (3 / 5) = 26 / 125 ∧
    (2 / 5 : ℝ) ^ 2 * (3 - 2 / 5) / 2 = 26 / 125 := by
  norm_num

/-- The cubic orbit from `√3` reaches `0` after one step and stays there. -/
example (k : ℕ) : (oddScalar cubicCoeffs)^[0] √3 = √3 ∧
    (oddScalar cubicCoeffs)^[k + 1] √3 = 0 :=
  ⟨rfl, cubic_iterate_succ_sqrt_three k⟩

/-- The polynomial `s³ - 3s - 4` has a root between `2.19` and `2.2`. -/
example : ∃ s ∈ Ioo (219 / 100 : ℝ) (22 / 10), s ^ 3 - 3 * s - 4 = 0 := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ 3 - 3 * s - 4) (Icc (219 / 100) (22 / 10)) := by
    fun_prop
  have := intermediate_value_Ioo (by norm_num) hcont
  exact this ⟨by norm_num, by norm_num⟩

/-- Every real root of `s³ - 3s - 4` lies above `√3`, and its cubic orbit is `s, -2, 1, 1, …`.
So orbits above `√3` can still reach `1`, by way of a negative value. -/
example {s : ℝ} (hs : s ^ 3 - 3 * s - 4 = 0) (k : ℕ) :
    √3 < s ∧ oddScalar cubicCoeffs s = -2 ∧ (oddScalar cubicCoeffs)^[k + 2] s = 1 := by
  have h2 : 2 < s := by nlinarith [sq_nonneg (s + 1), sq_nonneg (s - 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  · rw [oddScalar_cubicCoeffs]
    linarith
  · have hm2 : oddScalar cubicCoeffs (-2) = 1 := by norm_num
    have h1 : oddScalar cubicCoeffs 1 = 1 := by norm_num
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
      oddScalar_cubicCoeffs s, show (3 * s - s ^ 3) / 2 = -2 by linarith, hm2]
    exact Function.iterate_fixed h1 k

/-- The defect of the quintic map at `3/10`, from the definition and from the factorization. -/
example : 1 - oddScalar quinticCoeffs (3 / 10) = 376271 / 800000 ∧
    (1 - 3 / 10 : ℝ) ^ 3 * (3 * (3 / 10) ^ 2 + 9 * (3 / 10) + 8) / 8 = 376271 / 800000 := by
  norm_num

/-- The defect of the quintic map at `7/10`, from the definition and from the factorization. -/
example : 1 - oddScalar quinticCoeffs (7 / 10) = 42579 / 800000 ∧
    (1 - 7 / 10 : ℝ) ^ 3 * (3 * (7 / 10) ^ 2 + 9 * (7 / 10) + 8) / 8 = 42579 / 800000 := by
  norm_num

/-- The defect of the quintic map at `13/10` is negative: the quintic overshoots `1` there. -/
example : 1 - oddScalar quinticCoeffs (13 / 10) = -66879 / 800000 ∧
    (1 - 13 / 10 : ℝ) ^ 3 * (3 * (13 / 10) ^ 2 + 9 * (13 / 10) + 8) / 8 = -66879 / 800000 := by
  norm_num

/-- The quintic map fixes `1`, with derivative `0` there. -/
example : oddScalar quinticCoeffs 1 = 1 ∧ deriv (oddScalar quinticCoeffs) 1 = 0 := by
  rw [(hasDerivAt_oddScalar_quinticCoeffs 1).deriv]
  norm_num

/-- The cofactor `(3t² + 9t + 8)/8` of the quintic defect has greatest value `5/2` on `[0, 1]`,
attained at `t = 1`. -/
example : IsGreatest ((fun t : ℝ ↦ (3 * t ^ 2 + 9 * t + 8) / 8) '' Icc 0 1) (5 / 2) := by
  refine ⟨⟨1, ⟨by norm_num, le_rfl⟩, by norm_num⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  nlinarith [ht.1, ht.2]

end TauCeti
