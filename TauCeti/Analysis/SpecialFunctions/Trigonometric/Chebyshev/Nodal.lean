/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots

/-!
# The node polynomial of the Chebyshev points

This file computes the node polynomial of the Chebyshev points of the first kind
`chebyshevRoot n i = cos ((2 i + 1) π / (2 n))`: the node polynomial
`∏ i < n, (X - chebyshevRoot n i)` of the `n` points is `T n / 2 ^ (n - 1)`, so its absolute
value is at most `(2 ^ (n - 1))⁻¹` on `[-1, 1]`. For `n + 1` points this is
`T (n + 1) / 2 ^ n` and the bound `2⁻ⁿ`. With the interpolation error formula, this bounds
the error of polynomial interpolation at the Chebyshev points.

## Main declarations

* `TauCeti.nodal_range_chebyshevRoot`: the node polynomial of the `n` points
  `chebyshevRoot n i`, `i < n`, is `T n / 2 ^ (n - 1)`.
* `TauCeti.nodal_chebyshevRoot`: the node polynomial of the `n + 1` points
  `chebyshevRoot (n + 1) i`, `i ≤ n`, is `T (n + 1) / 2 ^ n`.
* `TauCeti.abs_eval_nodal_range_chebyshevRoot_le`,
  `TauCeti.abs_eval_nodal_chebyshevRoot_le`: on `[-1, 1]` these node polynomials have absolute
  value at most `(2 ^ (n - 1))⁻¹` and `2⁻ⁿ`.

## References

The node polynomial follows from Mathlib's `Polynomial.Chebyshev.roots_T_real` (through
`TauCeti.roots_T_real_eq_map_chebyshevRoot`) with the factorization
`Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C` of a polynomial with as many roots as its
degree.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial Polynomial.Chebyshev

/-- The node polynomial of the `n` Chebyshev points `chebyshevRoot n i`, `i < n`, is
`T n / 2 ^ (n - 1)`. For `n = 0` both sides are `1`. -/
theorem nodal_range_chebyshevRoot (n : ℕ) :
    Lagrange.nodal (Finset.range n) (chebyshevRoot n) = C ((2 : ℝ) ^ (n - 1))⁻¹ * T ℝ n := by
  have hcard : Multiset.card (T ℝ n).roots = (T ℝ n).natDegree := by
    rw [roots_T_real_eq_map_chebyshevRoot, natDegree_T, Int.natAbs_natCast, Multiset.card_map,
      Multiset.card_range]
  calc Lagrange.nodal (Finset.range n) (chebyshevRoot n)
      = ((T ℝ n).roots.map fun a ↦ X - C a).prod := by
        rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, Finset.range_val,
          roots_T_real_eq_map_chebyshevRoot, Multiset.map_map, Function.comp_def]
    _ = C ((2 : ℝ) ^ (n - 1))⁻¹ *
          (C (T ℝ n).leadingCoeff * ((T ℝ n).roots.map fun a ↦ X - C a).prod) := by
        rw [leadingCoeff_T, Int.natAbs_natCast, ← mul_assoc, ← Polynomial.C_mul,
          inv_mul_cancel₀ (by positivity), C_1, one_mul]
    _ = C ((2 : ℝ) ^ (n - 1))⁻¹ * T ℝ n := by
        rw [C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]

/-- The node polynomial of the `n + 1` Chebyshev points `chebyshevRoot (n + 1) i`, `i ≤ n`, is
`T (n + 1) / 2 ^ n`. -/
theorem nodal_chebyshevRoot (n : ℕ) :
    Lagrange.nodal (Finset.range (n + 1)) (chebyshevRoot (n + 1)) =
      C ((2 : ℝ) ^ n)⁻¹ * T ℝ ((n : ℤ) + 1) := by
  rw [nodal_range_chebyshevRoot, Nat.add_sub_cancel, Nat.cast_succ]

/-- On `[-1, 1]` the node polynomial of the `n` Chebyshev points `chebyshevRoot n i`, `i < n`,
has absolute value at most `(2 ^ (n - 1))⁻¹`. -/
theorem abs_eval_nodal_range_chebyshevRoot_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Lagrange.nodal (Finset.range n) (chebyshevRoot n)).eval x| ≤ ((2 : ℝ) ^ (n - 1))⁻¹ := by
  rw [nodal_range_chebyshevRoot, eval_mul, eval_C, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_eval_T_real_le_one _ (abs_le.mpr hx))

/-- On `[-1, 1]` the node polynomial of the `n + 1` Chebyshev points `chebyshevRoot (n + 1) i`,
`i ≤ n`, has absolute value at most `2⁻ⁿ`. -/
theorem abs_eval_nodal_chebyshevRoot_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Lagrange.nodal (Finset.range (n + 1)) (chebyshevRoot (n + 1))).eval x| ≤
      ((2 : ℝ) ^ n)⁻¹ := by
  simpa only [Nat.add_sub_cancel] using abs_eval_nodal_range_chebyshevRoot_le (n + 1) hx

end TauCeti
