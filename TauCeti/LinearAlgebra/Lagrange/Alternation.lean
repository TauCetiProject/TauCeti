/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Lagrange.Newton

/-!
# Polynomials with weakly alternating values

A nonzero polynomial of degree at most `n` over a linearly ordered commutative ring cannot have
values `p(x₀) ≥ 0, p(x₁) ≤ 0, p(x₂) ≥ 0, …` of weakly alternating signs at `n + 2` increasing
points; here some of the values may vanish. Indeed the `(n + 1)`-st divided difference of `p` at
these points vanishes, and its weights alternate strictly in sign, so all the values are zero.

## Main results

* `Polynomial.eq_zero_of_forall_neg_one_pow_mul_eval_nonneg`: such a polynomial is zero.
-/

public section

open Finset Lagrange

namespace Polynomial

variable {R : Type*} [CommRing R] {M : ℕ}

/-- A polynomial `p` of degree less than `M - 1` whose values at `M` increasing points `xᵢ`
alternate weakly in sign, `(-1)ⁱ p(xᵢ) ≥ 0`, is zero. -/
theorem eq_zero_of_forall_neg_one_pow_mul_eval_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {p : R[X]} (hp : p.natDegree + 1 < M) {x : Fin M → R} (hx : StrictMono x)
    (h : ∀ i : Fin M, 0 ≤ (-1) ^ (i : ℕ) * p.eval (x i)) : p = 0 := by
  have hpos := neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono hx
  have hsum := sum_eval_mul_prod_erase_eval_derivative_nodal_eq_zero (s := univ)
    (by rwa [card_fin]) x
  set w : Fin M → R := fun j ↦ (derivative (nodal univ x)).eval (x j)
  -- After multiplication by a common sign, all terms of the divided difference are nonnegative.
  have hterm (i : Fin M) : (-1) ^ (M - 1) * (∏ j : Fin M, (-1) ^ (M - 1 - (j : ℕ))) *
      (p.eval (x i) * ∏ j ∈ univ.erase i, w j) =
        (-1) ^ (i : ℕ) * p.eval (x i) * ∏ j ∈ univ.erase i, ((-1) ^ (M - 1 - (j : ℕ)) * w j) := by
    have hsign : (-1 : R) ^ (M - 1) * (-1) ^ (M - 1 - (i : ℕ)) = (-1) ^ (i : ℕ) := by
      rw [← pow_add, show M - 1 + (M - 1 - (i : ℕ)) = i + 2 * (M - 1 - (i : ℕ)) by omega, pow_add,
        pow_mul, neg_one_sq, one_pow, mul_one]
    rw [← mul_prod_erase univ _ (mem_univ i), prod_mul_distrib, ← hsign]
    ring
  have hprod (i : Fin M) : 0 < ∏ j ∈ univ.erase i, ((-1) ^ (M - 1 - (j : ℕ)) * w j) :=
    prod_pos fun j _ ↦ hpos j
  have hzero := (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (h i) (hprod i).le).1 <| by
    rw [← sum_congr rfl fun i _ ↦ hterm i, ← mul_sum, hsum, mul_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hx.injective (fun i ↦ ?_)
    (by rw [Fintype.card_fin]; omega)
  simpa [(hprod i).ne'] using hzero i (mem_univ i)

end Polynomial
