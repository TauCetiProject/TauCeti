/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Maclaurin
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The even oscillatory Weber solution near the origin

The Maclaurin series of the normalized even solution
`w₁(a, x) = Re u₁(−ia, e^{iπ/4} x)` of `w'' = (a − x²/4) w` gives an error of order
`x^{2N}` after truncation to `N` terms. At `a = 0` the quadratic and sextic terms vanish,
so the quartic approximation `1 − x⁴/48` already has error `O(x⁸)`.

The series and coefficient recurrence are DLMF [12.14.9 and 12.14.11](https://dlmf.nist.gov/12.14).
The tail estimate uses `TauCeti.isBigO_pow_of_hasSum_mul_pow_mul_add` as in
`TauCeti.sinIntegral_sub_sum_isBigO_pow`.
-/

public section

open Complex TauCeti
open scoped Asymptotics Nat Real Topology

namespace Real

/-- Truncating the series of the even oscillatory Weber solution (DLMF 12.14.9)
before index `N` leaves a remainder `O(x^{2N})` as `x → 0`. -/
theorem isBigO_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul_sub_sum (a : ℝ) (N : ℕ) :
    (fun x : ℝ ↦ (parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x)).re -
      ∑ n ∈ Finset.range N, parabolicCylinderWEvenCoeff a n * x ^ (2 * n) / (2 * n)!)
      =O[𝓝 0] fun x ↦ x ^ (2 * N) := by
  refine isBigO_pow_of_hasSum_mul_pow_mul_add (m := 2)
    (c := fun n ↦ parabolicCylinderWEvenCoeff a (n + N) / (2 * (n + N))!)
    (.of_forall fun x ↦ ((hasSum_nat_add_iff' N).2
      (hasSum_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul a x)).congr_fun fun n ↦ ?_)
  rw [Nat.mul_add, div_mul_eq_mul_div]

end Real

namespace TauCeti

/-- At parameter zero the normalized even solution of `w'' = −x²w/4` satisfies
`w₁(0, x) = 1 − x⁴/48 + O(x⁸)` as `x → 0`. -/
theorem isBigO_re_parabolicCylinderEven_zero_left_sub :
    (fun x : ℝ ↦ (parabolicCylinderEven 0 (Complex.exp (π * I / 4) * x)).re -
      (1 - x ^ 4 / 48)) =O[𝓝 0] fun x ↦ x ^ 8 := by
  refine (Real.isBigO_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul_sub_sum 0 4).congr_left
    fun x ↦ ?_
  norm_num [Finset.sum_range_succ, Real.parabolicCylinderWEvenCoeff_add_two 0 0,
    Real.parabolicCylinderWEvenCoeff_add_two 0 1, Nat.factorial]
  ring

end TauCeti
