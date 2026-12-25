/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.NewtonSchulz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Checks for the cubic and quintic Newton–Schulz maps and Muon's quintic

These checks pin down the conventions of `TauCeti.oddScalar`, `TauCeti.cubicCoeffs`,
`TauCeti.quinticCoeffs` and `TauCeti.muonCoeffs`, and show where the convergence statements stop.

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
* Muon's quintic sends `1/2` to `1.188859375` and `5/4` to `482959/409600 ≈ 1.1791`.
* Its positive fixed points lie in `(0.86, 0.87)` and `(1.26, 1.27)`, on either side of `1`.
* It maps the band `[17/25, 5/4]` into `[0.6818, 482959/409600]`, and `m(1.05) < 0.682`, so the
  lower end `17/25` of the band leaves a margin of less than `0.002`.
* On `(0, 3/10]` the least value of `m(t)/t` is `3.03120515`, at `3/10`, so the factor `3` in
  `three_mul_le_oddScalar_muonCoeffs` is close to optimal there.
* The entry time `1 + ⌈log₃ (3 / (10 s))⌉₊` at `s = 1/1000` is `7`.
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
  have hsmap : oddScalar cubicCoeffs s = -2 := by
    rw [oddScalar_cubicCoeffs]
    linarith
  have hm2 : oddScalar cubicCoeffs (-2) = 1 := by norm_num
  refine ⟨?_, hsmap, ?_⟩
  · rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hsmap, hm2]
    exact Function.iterate_fixed (by norm_num) k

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

/-- Muon's quintic sends `1/2` to `1.188859375` and `5/4` to `482959/409600`. -/
example : oddScalar muonCoeffs (1 / 2) = 1188859375 / 1000000000 ∧
    oddScalar muonCoeffs (5 / 4) = 482959 / 409600 := by
  norm_num

/-- Muon's quintic has a fixed point between `0.86` and `0.87`. -/
example : ∃ t ∈ Ioo (86 / 100 : ℝ) (87 / 100), Function.IsFixedPt (oddScalar muonCoeffs) t := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ 20315 / 10000 * t ^ 4 - 4775 / 1000 * t ^ 2 + 24445 / 10000)
      (Icc (86 / 100) (87 / 100)) := by
    fun_prop
  obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo' (by norm_num) hcont
    (show (0 : ℝ) ∈ Ioo _ _ by norm_num)
  exact ⟨t, ht, isFixedPt_oddScalar_muonCoeffs_iff.2 (Or.inr h0)⟩

/-- Muon's quintic has a fixed point between `1.26` and `1.27`. -/
example : ∃ t ∈ Ioo (126 / 100 : ℝ) (127 / 100), Function.IsFixedPt (oddScalar muonCoeffs) t := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ 20315 / 10000 * t ^ 4 - 4775 / 1000 * t ^ 2 + 24445 / 10000)
      (Icc (126 / 100) (127 / 100)) := by
    fun_prop
  obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (0 : ℝ) ∈ Ioo _ _ by norm_num)
  exact ⟨t, ht, isFixedPt_oddScalar_muonCoeffs_iff.2 (Or.inr h0)⟩

/-- Muon's quintic maps the band `[17/25, 5/4]` into `[0.6818, m(5/4)]`. The lower bound comes
from the local minimum of `m` near `1.05014`. -/
example : MapsTo (oddScalar muonCoeffs) (Icc (17 / 25) (5 / 4))
    (Icc (6818 / 10000) (482959 / 409600)) := by
  intro t ht
  have h1 := sub_nonneg.2 ht.1
  have h2 := sub_nonneg.2 ht.2
  rw [oddScalar_muonCoeffs]
  constructor
  · have hr := sq_nonneg (t - 105014 / 100000)
    nlinarith [mul_nonneg h1 hr, mul_nonneg (mul_nonneg h1 h1) hr,
      mul_nonneg (mul_nonneg h1 (mul_nonneg h1 h1)) hr]
  · nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h2,
      mul_nonneg (mul_nonneg h1 h1) h2, sq_nonneg (t - 1)]

/-- Muon's quintic takes a value below `0.682` at `1.05`, inside the band. -/
example : oddScalar muonCoeffs (105 / 100) < 682 / 1000 := by
  norm_num

/-- On `(0, 3/10]` the least value of `m(t)/t` is `3.03120515`, attained at `3/10`. -/
example : IsLeast ((fun t : ℝ ↦ oddScalar muonCoeffs t / t) '' Ioc 0 (3 / 10))
    (303120515 / 100000000) := by
  refine ⟨⟨3 / 10, ⟨by norm_num, le_rfl⟩, by norm_num⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [le_div_iff₀ ht.1, oddScalar_muonCoeffs]
  have h1 := ht.1.le
  have h2 := sub_nonneg.2 ht.2
  nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) (mul_nonneg h1 h1),
    mul_nonneg (mul_nonneg h1 h2) (mul_nonneg h1 (sq_nonneg t))]

/-- The entry time of the Muon band at `s = 1/1000` is `1 + 6 = 7`. -/
example : ⌈Real.logb 3 (3 / (10 * (1 / 1000 : ℝ)))⌉₊ = 6 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  constructor
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num

end TauCeti
