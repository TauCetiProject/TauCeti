/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal

/-!
# The Lagrange basis of the Chebyshev points

Let `θᵢ = (2 i + 1) π / (2 n)`, so that `chebyshevRoot n i = cos θᵢ`, and let
`ω = T n / 2 ^ (n - 1)` be the node polynomial of the `n` points `chebyshevRoot n i`, `i < n`
(`TauCeti.nodal_range_chebyshevRoot`). This file computes the nodal weights
`wᵢ = ω′(cos θᵢ)⁻¹` of these points and their Lagrange basis polynomials `ℓᵢ`.

The derivative of `T n` satisfies `T n ′(cos θᵢ) sin θᵢ = n (-1) ^ i`. This follows from
`T n ′ = n U (n - 1)` (`Polynomial.Chebyshev.T_derivative_eq_U`), from
`U (n - 1) (cos θ) sin θ = sin (n θ)` (`Polynomial.Chebyshev.U_real_cos`), and from
`n θᵢ = i π + π / 2`. For `i < n`, this gives the nodal weight
`wᵢ = 2 ^ (n - 1) (-1) ^ i sin θᵢ / n`. Away from the node, `ℓᵢ(x) = ω(x) wᵢ / (x - cos θᵢ)`
gives `ℓᵢ(x) = (-1) ^ i sin θᵢ T n (x) / (n (x - cos θᵢ))`.

## Main statements

* `TauCeti.eval_derivative_T_real_chebyshevRoot_mul_sin`:
  `T n ′(chebyshevRoot n i) · sin θᵢ = n (-1) ^ i`.
* `TauCeti.nodalWeight_range_chebyshevRoot`: for `i < n`, `wᵢ = 2 ^ (n - 1) (-1) ^ i sin θᵢ / n`.
* `TauCeti.eval_basis_range_chebyshevRoot`: for `i < n` and `x ≠ chebyshevRoot n i`,
  `ℓᵢ(x) = (-1) ^ i sin θᵢ T n (x) / (n (x - chebyshevRoot n i))`.
-/

public section

namespace TauCeti

open Finset Polynomial Polynomial.Chebyshev Real

/-- The derivative of `T n` at the Chebyshev point `chebyshevRoot n i = cos θᵢ`,
`θᵢ = (2 i + 1) π / (2 n)`, satisfies `T n ′(cos θᵢ) sin θᵢ = n (-1) ^ i`. For `n = 0` both sides
are `0`. -/
theorem eval_derivative_T_real_chebyshevRoot_mul_sin (n i : ℕ) :
    (derivative (T ℝ n)).eval (chebyshevRoot n i) * sin ((2 * i + 1) * π / (2 * n)) =
      n * (-1) ^ i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  -- `T n ′ = n U (n - 1)` and `U (n - 1) (cos θ) sin θ = sin (n θ)`.
  have hU (θ : ℝ) : (derivative (T ℝ n)).eval (cos θ) * sin θ = n * sin (n * θ) := by
    rw [T_derivative_eq_U, eval_mul, eval_intCast, mul_assoc, U_real_cos, Int.cast_sub,
      Int.cast_natCast, Int.cast_one, sub_add_cancel]
  -- `n θᵢ = i π + π / 2`, so `sin (n θᵢ) = cos (i π) = (-1) ^ i`.
  have hθ : (n : ℝ) * ((2 * i + 1) * π / (2 * n)) = i * π + π / 2 := by
    field_simp
  rw [chebyshevRoot_def, hU, hθ, sin_add_pi_div_two, cos_nat_mul_pi]

/-- The nodal weight of the Chebyshev point `chebyshevRoot n i`, `i < n`, among the `n` points
`chebyshevRoot n j`, `j < n`, is `2 ^ (n - 1) (-1) ^ i sin ((2 i + 1) π / (2 n)) / n`. -/
theorem nodalWeight_range_chebyshevRoot {n i : ℕ} (hi : i < n) :
    Lagrange.nodalWeight (range n) (chebyshevRoot n) i =
      2 ^ (n - 1) * (-1) ^ i * sin ((2 * i + 1) * π / (2 * n)) / n := by
  have hT := eval_derivative_T_real_chebyshevRoot_mul_sin n i
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : (n : ℝ) * (-1) ^ i ≠ 0 := mul_ne_zero hn (pow_ne_zero _ (by norm_num))
  have hsin : sin ((2 * i + 1) * π / (2 * n)) ≠ 0 :=
    right_ne_zero_of_mul (a := (derivative (T ℝ n)).eval (chebyshevRoot n i)) <| by
      rw [hT]
      exact hne
  have hsq : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  -- The inverse of the derivative: `T n ′(chebyshevRoot n i)⁻¹ = (-1) ^ i sin θᵢ / n`.
  have hw : ((derivative (T ℝ n)).eval (chebyshevRoot n i))⁻¹ =
      (-1) ^ i * sin ((2 * i + 1) * π / (2 * n)) / n := by
    rw [eq_div_of_mul_eq hsin hT, inv_div, div_eq_div_iff hne hn]
    linear_combination -(sin ((2 * i + 1) * π / (2 * n)) * n) * hsq
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_range.mpr hi), nodal_range_chebyshevRoot,
    derivative_C_mul, eval_mul, eval_C, mul_inv, inv_inv, hw]
  ring

/-- Away from its node, the Lagrange basis polynomial `ℓᵢ`, `i < n`, of the `n` Chebyshev points
`chebyshevRoot n j`, `j < n`, is
`ℓᵢ(x) = (-1) ^ i sin ((2 i + 1) π / (2 n)) T n (x) / (n (x - chebyshevRoot n i))`. -/
theorem eval_basis_range_chebyshevRoot {n i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ≠ chebyshevRoot n i) :
    (Lagrange.basis (range n) (chebyshevRoot n) i).eval x =
      (-1) ^ i * sin ((2 * i + 1) * π / (2 * n)) * (T ℝ n).eval x /
        (n * (x - chebyshevRoot n i)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx' : x - chebyshevRoot n i ≠ 0 := sub_ne_zero.mpr hx
  rw [Lagrange.eval_basis_not_at_node (mem_range.mpr hi) hx, nodalWeight_range_chebyshevRoot hi,
    nodal_range_chebyshevRoot, eval_mul, eval_C]
  field_simp

end TauCeti
