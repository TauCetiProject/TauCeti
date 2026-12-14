/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.Polynomial.Runge.Chebyshev
public import TauCeti.Analysis.Polynomial.Runge.Equispaced

/-!
# Runge's function at nine and seventeen points

Runge's function `f(x) = 1 / (1 + 25 x²)` interpolated at `9` and at `17` points of `[-1, 1]`,
equally spaced and Chebyshev, the cases `n = 8` and `n = 16` of Runge's example.

* *Equally spaced points.* At the midpoint `1 - 1 / n` of the last gap the error is computed
  exactly from `TauCeti.rungeFunction_sub_eval_interpolate`. For `9` points it is
  `10658935546875 / 12103242907648 ≈ 0.8807` at `7 / 8`; for `17` points it is about `10.217` at
  `15 / 16`, in particular more than `10`. Doubling the number of points makes the interpolant
  more than ten times worse there, while the general lower bound
  `TauCeti.pow_div_le_abs_rungeFunction_sub_interpolate_equispaced` only gives about `6.3 · 10⁻⁴`
  for `n = 16`.
* *Chebyshev points.* On all of `[-1, 1]` the error is at most `7 / 20` for `9` points and at most
  `7 / 100` for `17` points, from `TauCeti.abs_rungeFunction_sub_interpolate_chebyshevRoot_le`
  and the estimate `arsinh (1 / 5) = log ρ` with `ρ = (1 + √26) / 5 ≥ 1.2198`. (The largest
  errors on a fine grid are about `0.171` and `0.0326`.)

So already at `9` points the Chebyshev interpolant is better everywhere on `[-1, 1]` than the
equally spaced one is at `7 / 8`, and at `17` points by a factor of more than `140`.

## References

* C. Runge, *Über empirische Funktionen und die Interpolation zwischen äquidistanten Ordinaten*,
  Z. Math. Phys. 46 (1901), 224–243.
-/

public section

namespace TauCeti.Examples.Runge

open Complex Finset

/-- The interpolation error of Runge's function at the `n + 1` equally spaced points of `[-1, 1]`
is `ω(x) · (-x / (x² + 1 / 25) / c) / 5`, where `ω` is the node polynomial, once `ω(i / 5)` is
known to be `c i` for a real `c`. -/
private theorem rungeFunction_sub_eval_interpolate_equispacedNode_of_prod_eq {n : ℕ} (hn : n ≠ 0)
    {c : ℝ} (hW : ∏ j ∈ range (n + 1), (I / 5 - (equispacedNode n j : ℂ)) = (c : ℂ) * I)
    (x : ℝ) :
    rungeFunction x - (Lagrange.interpolate (range (n + 1)) (equispacedNode n)
      fun j ↦ rungeFunction (equispacedNode n j)).eval x =
      (∏ j ∈ range (n + 1), (x - equispacedNode n j)) * (-x / (x ^ 2 + 1 / 25) / c) / 5 := by
  rw [rungeFunction_sub_eval_interpolate (equispacedNode_injective hn).injOn,
    Lagrange.eval_nodal, Lagrange.eval_nodal, hW]
  congr 2
  simp [Complex.inv_im, Complex.normSq_apply]
  ring

/-- The interpolation error of Runge's function at the `9` equally spaced points of `[-1, 1]`,
evaluated at `7 / 8`, is exactly `10658935546875 / 12103242907648 ≈ 0.8807`. -/
theorem rungeFunction_sub_eval_interpolate_equispacedNode_eight :
    rungeFunction (7 / 8) - (Lagrange.interpolate (range 9) (equispacedNode 8)
      fun j ↦ rungeFunction (equispacedNode 8 j)).eval (7 / 8) =
      10658935546875 / 12103242907648 := by
  have hW : ∏ j ∈ range 9, (I / 5 - (equispacedNode 8 j : ℂ)) =
      ((3725137 / 1000000000 : ℝ) : ℂ) * I := by
    simp only [prod_range_succ, prod_range_zero, equispacedNode_def]
    apply Complex.ext <;> norm_num
  refine (rungeFunction_sub_eval_interpolate_equispacedNode_of_prod_eq (n := 8) (by norm_num)
    hW _).trans ?_
  simp only [prod_range_succ, prod_range_zero, equispacedNode_def]
  norm_num

/-- The interpolation error of Runge's function at the `17` equally spaced points of `[-1, 1]`,
evaluated at `15 / 16`, is exactly
`1713299500215053558349609375 / 167684535262828577312210944 ≈ 10.217`. -/
theorem rungeFunction_sub_eval_interpolate_equispacedNode_sixteen :
    rungeFunction (15 / 16) - (Lagrange.interpolate (range 17) (equispacedNode 16)
      fun j ↦ rungeFunction (equispacedNode 16 j)).eval (15 / 16) =
      1713299500215053558349609375 / 167684535262828577312210944 := by
  have hW : ∏ j ∈ range 17, (I / 5 - (equispacedNode 16 j : ℂ)) =
      ((85094646438078017 / 6553600000000000000000 : ℝ) : ℂ) * I := by
    simp only [prod_range_succ, prod_range_zero, equispacedNode_def]
    apply Complex.ext <;> norm_num
  refine (rungeFunction_sub_eval_interpolate_equispacedNode_of_prod_eq (n := 16) (by norm_num)
    hW _).trans ?_
  simp only [prod_range_succ, prod_range_zero, equispacedNode_def]
  norm_num

/-- At the `17` equally spaced points of `[-1, 1]` the interpolant of Runge's function misses it
at `15 / 16` by more than `10`. -/
theorem ten_lt_rungeFunction_sub_eval_interpolate_equispacedNode_sixteen :
    10 < rungeFunction (15 / 16) - (Lagrange.interpolate (range 17) (equispacedNode 16)
      fun j ↦ rungeFunction (equispacedNode 16 j)).eval (15 / 16) := by
  rw [rungeFunction_sub_eval_interpolate_equispacedNode_sixteen]
  norm_num

/-- A lower bound for `sinh (k arsinh (1 / 5))`: with `ρ = exp (arsinh (1 / 5)) = (1 + √26) / 5`,
it is `(ρ ^ k - ρ ^ (-k)) / 2`, and `ρ ≥ 1.2198`. -/
private theorem le_sinh_mul_arsinh_one_div_five (k : ℕ) :
    ((6099 / 5000 : ℝ) ^ k - ((6099 / 5000 : ℝ) ^ k)⁻¹) / 2 ≤
      Real.sinh (k * Real.arsinh (1 / 5)) := by
  set ρ := Real.exp (Real.arsinh (1 / 5))
  have hρ : 6099 / 5000 ≤ ρ := by
    have hs : (5099 / 5000 : ℝ) ≤ √(1 + (1 / 5) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
    simp only [ρ, Real.exp_arsinh]
    linarith
  have hk : (6099 / 5000 : ℝ) ^ k ≤ ρ ^ k := pow_le_pow_left₀ (by norm_num) hρ k
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_natCast_mul]
  gcongr

/-- The Chebyshev bound with `ρ` replaced by `6099 / 5000`: on `[-1, 1]` the interpolant of
Runge's function at the `n + 1` Chebyshev points errs by at most
`2 / (ρ ^ (n + 1) - ρ ^ -(n + 1))`. -/
private theorem abs_rungeFunction_sub_interpolate_chebyshevRoot_le_two_div (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |rungeFunction x - (Lagrange.interpolate (range (n + 1)) (chebyshevRoot (n + 1))
      fun i ↦ rungeFunction (chebyshevRoot (n + 1) i)).eval x| ≤
      2 / ((6099 / 5000 : ℝ) ^ (n + 1) - ((6099 / 5000 : ℝ) ^ (n + 1))⁻¹) := by
  refine (abs_rungeFunction_sub_interpolate_chebyshevRoot_le n hx).trans ?_
  have h := le_sinh_mul_arsinh_one_div_five (n + 1)
  push_cast at h
  have h1 : 1 < (6099 / 5000 : ℝ) ^ (n + 1) := one_lt_pow₀ (by norm_num) n.succ_ne_zero
  have hpos : 0 < ((6099 / 5000 : ℝ) ^ (n + 1) - ((6099 / 5000 : ℝ) ^ (n + 1))⁻¹) / 2 := by
    have := inv_lt_one_of_one_lt₀ h1
    linarith
  exact (one_div_le_one_div_of_le hpos h).trans_eq (one_div_div _ _)

/-- On `[-1, 1]` the interpolant of Runge's function at the `9` Chebyshev points errs by at most
`7 / 20`. -/
theorem abs_rungeFunction_sub_interpolate_chebyshevRoot_nine_le {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |rungeFunction x - (Lagrange.interpolate (range 9) (chebyshevRoot 9)
      fun i ↦ rungeFunction (chebyshevRoot 9 i)).eval x| ≤ 7 / 20 :=
  (abs_rungeFunction_sub_interpolate_chebyshevRoot_le_two_div 8 hx).trans (by norm_num)

/-- On `[-1, 1]` the interpolant of Runge's function at the `17` Chebyshev points errs by at most
`7 / 100`. -/
theorem abs_rungeFunction_sub_interpolate_chebyshevRoot_seventeen_le {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |rungeFunction x - (Lagrange.interpolate (range 17) (chebyshevRoot 17)
      fun i ↦ rungeFunction (chebyshevRoot 17 i)).eval x| ≤ 7 / 100 :=
  (abs_rungeFunction_sub_interpolate_chebyshevRoot_le_two_div 16 hx).trans (by norm_num)

end TauCeti.Examples.Runge
