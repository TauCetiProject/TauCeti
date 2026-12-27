/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal
import TauCeti.LinearAlgebra.Lagrange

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

At the zeros `cos θᵢ` of `T (n + 1)` the Chebyshev polynomial of the second kind takes the values
`U n (cos θᵢ) = (-1) ^ i / sin θᵢ`, so the terms of its Lagrange interpolation formula are
`U n (cos θᵢ) ℓᵢ(x) = T (n + 1) (x) / ((n + 1) (x - cos θᵢ))`. When `x` lies outside the interval
spanned by the zeros, these terms all have the same sign. Hence `U n` is extremal there: a
polynomial of degree at most `n` dominated by `M |U n|` at the zeros of `T (n + 1)` is dominated by
`M |U n|` at every such `x`.

## Main statements

* `TauCeti.eval_derivative_T_real_chebyshevRoot_mul_sin`:
  `T n ′(chebyshevRoot n i) · sin θᵢ = n (-1) ^ i`.
* `TauCeti.nodalWeight_range_chebyshevRoot`: for `i < n`, `wᵢ = 2 ^ (n - 1) (-1) ^ i sin θᵢ / n`.
* `TauCeti.eval_basis_range_chebyshevRoot`: for `i < n` and `x ≠ chebyshevRoot n i`,
  `ℓᵢ(x) = (-1) ^ i sin θᵢ T n (x) / (n (x - chebyshevRoot n i))`.
* `TauCeti.eval_U_real_chebyshevRoot_mul_sin`: `U n (cos θᵢ) sin θᵢ = (-1) ^ i` at the zeros
  `cos θᵢ` of `T (n + 1)`.
* `TauCeti.eval_U_real_mul_eval_basis_chebyshevRoot`: the terms of the interpolation formula of
  `U n` at the zeros of `T (n + 1)`.
* `Polynomial.abs_eval_le_mul_abs_eval_U_of_forall_chebyshevRoot`: outside the interval spanned by
  the zeros of `T (n + 1)`, a bound `|p| ≤ M |U n|` at these zeros persists, for `p` of degree at
  most `n`.

## References

* A. Shadrin, *Twelve proofs of the Markov inequality*, in *Approximation Theory: a volume dedicated
  to Borislav Bojanov*, Marin Drinov Academic Publishing House, Sofia, 2004, §4.1. The comparison
  with `U n` is the interpolation step of I. Schur's proof given there.
* [Tau Ceti PR #55312](https://github.com/TauCetiProject/TauCeti/pull/55312) by Vilin97 (closed,
  unmerged), an earlier formalization, for the plan of the comparison with `U n` at the zeros of
  `T (n + 1)`.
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

/-- At the zero `chebyshevRoot (n + 1) i = cos θᵢ` of `T (n + 1)`, `θᵢ = (2 i + 1) π / (2 (n + 1))`,
the Chebyshev polynomial of the second kind satisfies `U n (cos θᵢ) sin θᵢ = (-1) ^ i`. -/
theorem eval_U_real_chebyshevRoot_mul_sin (n i : ℕ) :
    (U ℝ n).eval (chebyshevRoot (n + 1) i) * sin ((2 * i + 1) * π / (2 * (n + 1 : ℕ))) =
      (-1) ^ i := by
  have h := eval_derivative_T_real_chebyshevRoot_mul_sin (n + 1) i
  rw [T_derivative_eq_U, Nat.cast_succ, add_sub_cancel_right, eval_mul, mul_assoc] at h
  refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := ℝ) n) ?_
  simpa using h

/-- The `i`-th term of the Lagrange interpolation formula of `U n` at the zeros of `T (n + 1)` is
`T (n + 1) (x) / ((n + 1) (x - chebyshevRoot (n + 1) i))`, away from the node. -/
theorem eval_U_real_mul_eval_basis_chebyshevRoot {n i : ℕ} (hi : i < n + 1) {x : ℝ}
    (hx : x ≠ chebyshevRoot (n + 1) i) :
    (U ℝ n).eval (chebyshevRoot (n + 1) i) *
        (Lagrange.basis (range (n + 1)) (chebyshevRoot (n + 1)) i).eval x =
      (T ℝ (n + 1 : ℕ)).eval x / ((n + 1 : ℕ) * (x - chebyshevRoot (n + 1) i)) := by
  rw [eval_basis_range_chebyshevRoot hi hx, mul_div_assoc']
  congr 1
  linear_combination (T ℝ (n + 1 : ℕ)).eval x * (-1) ^ i * eval_U_real_chebyshevRoot_mul_sin n i +
    (T ℝ (n + 1 : ℕ)).eval x * neg_one_pow_mul_neg_one_pow (α := ℝ) i

/-- Outside the interval spanned by the zeros of `T (n + 1)`, the terms of the Lagrange
interpolation formula of `U n` at these zeros have the same sign, so their absolute values add up
to `|U n|`. -/
private theorem sum_abs_eval_U_mul_eval_basis {n : ℕ} {x : ℝ} (hx : chebyshevRoot (n + 1) 0 < |x|) :
    ∑ i ∈ range (n + 1), |(U ℝ n).eval (chebyshevRoot (n + 1) i) *
        (Lagrange.basis (range (n + 1)) (chebyshevRoot (n + 1)) i).eval x| =
      |(U ℝ n).eval x| := by
  have hlt (i : ℕ) : |chebyshevRoot (n + 1) i| < |x| :=
    (abs_chebyshevRoot_le_chebyshevRoot_zero _ i).trans_lt hx
  have hdeg : (U ℝ n).degree < #(range (n + 1)) := by
    rw [degree_U_natCast, card_range]
    exact_mod_cast n.lt_succ_self
  have hterm : ∀ i ∈ range (n + 1), (U ℝ n).eval (chebyshevRoot (n + 1) i) *
      (Lagrange.basis (range (n + 1)) (chebyshevRoot (n + 1)) i).eval x =
      (T ℝ (n + 1 : ℕ)).eval x / (n + 1 : ℕ) * (x - chebyshevRoot (n + 1) i)⁻¹ := fun i hi ↦ by
    rw [eval_U_real_mul_eval_basis_chebyshevRoot (mem_range.mp hi)
      (fun h ↦ (hlt i).ne (by rw [h])), div_mul_eq_div_div, div_eq_mul_inv _ (x - _)]
  have hsum := Lagrange.sum_aeval_basis_mul_algebraMap_eval (chebyshevRoot_injOn (n + 1)) hdeg x
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self_apply] at hsum
  rw [← hsum, sum_congr rfl fun i hi ↦ congrArg abs (hterm i hi),
    sum_congr rfl fun i hi ↦ (mul_comm _ _).trans (hterm i hi), ← mul_sum, abs_mul]
  simp only [abs_mul, ← mul_sum]
  congr 1
  rcases lt_or_ge x 0 with hneg | hpos
  · rw [← abs_neg, ← sum_neg_distrib, abs_sum_of_nonneg]
    · refine sum_congr rfl fun i _ ↦ abs_of_nonpos (inv_nonpos.mpr ?_)
      linarith [(abs_lt.mp (abs_of_neg hneg ▸ hlt i)).1]
    · refine fun i _ ↦ neg_nonneg.mpr (inv_nonpos.mpr ?_)
      linarith [(abs_lt.mp (abs_of_neg hneg ▸ hlt i)).1]
  · have hle (i : ℕ) : 0 ≤ (x - chebyshevRoot (n + 1) i)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (abs_le.mp (abs_of_nonneg hpos ▸ (hlt i).le)).2)
    rw [abs_sum_of_nonneg fun i _ ↦ hle i]
    exact sum_congr rfl fun i _ ↦ abs_of_nonneg (hle i)

end TauCeti

namespace Polynomial

open Finset Polynomial.Chebyshev TauCeti

/-- **Extremality of `U n` outside the zeros of `T (n + 1)`.** If `p` has degree at most `n` and
`|p| ≤ M |U n|` at the zeros of `T (n + 1)`, then `|p x| ≤ M |U n x|` for every `x` whose absolute
value is at least that of the largest zero `chebyshevRoot (n + 1) 0 = cos (π / (2 (n + 1)))`. -/
theorem abs_eval_le_mul_abs_eval_U_of_forall_chebyshevRoot {n : ℕ} {p : ℝ[X]} {M x : ℝ}
    (hp : p.natDegree ≤ n)
    (hM : ∀ i < n + 1, |p.eval (chebyshevRoot (n + 1) i)| ≤
      M * |(U ℝ n).eval (chebyshevRoot (n + 1) i)|)
    (hx : chebyshevRoot (n + 1) 0 ≤ |x|) :
    |p.eval x| ≤ M * |(U ℝ n).eval x| := by
  -- If equality holds in `hx`, then `x` is the first or the last zero.
  rcases hx.eq_or_lt with hx | hx
  · rcases eq_or_eq_neg_of_abs_eq hx.symm with rfl | rfl
    · exact hM 0 n.succ_pos
    · rw [← chebyshevRoot_sub_one_sub n.succ_pos]
      exact hM _ (by omega)
  have hdeg : p.degree < #(range (n + 1)) := by
    rw [card_range]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast n.lt_succ_self)
  have hsum := Lagrange.sum_aeval_basis_mul_algebraMap_eval (chebyshevRoot_injOn (n + 1)) hdeg x
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self_apply] at hsum
  rw [← hsum, ← sum_abs_eval_U_mul_eval_basis hx, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_mul, mul_comm, ← mul_assoc]
  gcongr
  exact hM i (mem_range.mp hi)

end Polynomial
