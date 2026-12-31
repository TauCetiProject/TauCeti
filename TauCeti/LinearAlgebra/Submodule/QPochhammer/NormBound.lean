/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import TauCeti.LinearAlgebra.Submodule.QPochhammer
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Algebra.Ring.QPochhammer.Order
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Complex

/-!
# A strict bound for weighted sums over the subspaces of a finite vector space

Let `K` be a finite division ring with `q = Nat.card K` elements and `V` a `K`-vector space of
dimension `2 * p`. For `y : ℂ` with `‖y‖ ^ 2 ≤ q ^ k`, weight each subspace `U` of `V` by
`(-q ^ p; q)_k * (-y) ^ dim U * q ^ (dim U).choose 2`. If `p` and `k` are positive, the total norm
of these weights is strictly less than `‖(-1; q)_(2 * p + k)‖ = ∏ j < 2 * p + k, (1 + q ^ j)`
(`TauCeti.sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt`). This is the hypothesis
on the total weight in the maximum principle `TauCeti.nonpos_of_mul_le_sum`.

It suffices to take `‖y‖ ^ 2 = q ^ k`, as the norm of each weight is monotone in `‖y‖`. By the
`q`-binomial theorem over subspaces, the total norm is then a product, and with `x = √q` the
bound reduces to an inequality of products of factors `1 + x ^ n`
(`TauCeti.prod_mul_prod_lt_prod_one_add_pow`, in `TauCeti.Algebra.Ring.QPochhammer.Order`).

## Main results

* `TauCeti.sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt`: the strict bound on the
  total norm of the weights.
* `Complex.norm_qPochhammer_neg_ofReal`, in `TauCeti.Analysis.SpecialFunctions.QPochhammer.Complex`:
  for real `x, q ≥ 0`, `‖(-x; q)_n‖ = ∏ i < n, (1 + x * q ^ i)`.

## Provenance

Adapted from `New.SiegelWeil.norm_qPochhammer_neg` (for `Complex.norm_qPochhammer_neg_ofReal`),
`New.SiegelWeil.norm_transferWeight` and `New.SiegelWeil.sum_norm_transferWeight_lt` in
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the weights are written out explicitly rather
than through Hecke operators at a place.
-/

public section

open Finset Module

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

/-- Let `V` have dimension `2 * p` over a finite division ring `K` with `q = Nat.card K` elements,
let `p` and `k` be positive and `y : ℂ` with `‖y‖ ^ 2 ≤ q ^ k`. Then the weights
`(-q ^ p; q)_k * ((-y) ^ dim U * q ^ (dim U).choose 2)` of the subspaces `U` of `V` have total norm
less than `‖(-1; q)_(2 * p + k)‖`. -/
theorem sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt [Fintype (Submodule K V)]
    {p k : ℕ}
    (hV : finrank K V = 2 * p) (hp : 0 < p) (hk : 0 < k) {y : ℂ}
    (hy : ‖y‖ ^ 2 ≤ (Nat.card K : ℝ) ^ k) :
    ∑ U : Submodule K V, ‖qPochhammer (-(Nat.card K : ℂ) ^ p) (Nat.card K : ℂ) k *
        ((-y) ^ finrank K U * (Nat.card K : ℂ) ^ (finrank K U).choose 2)‖ <
      ‖qPochhammer (-1 : ℂ) (Nat.card K : ℂ) (2 * p + k)‖ := by
  -- With `x = √q`, `‖y‖ ≤ x ^ k`, and for `‖y‖ = x ^ k` both sides are products by the
  -- `q`-binomial theorem.
  obtain ⟨x, hqx, hx⟩ : ∃ x : ℝ, x * x = Nat.card K ∧ 1 < x :=
    ⟨_, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Real.lt_sqrt_of_sq_lt (by simpa using Finite.one_lt_card (α := K))⟩
  have hxk : ‖y‖ ≤ x ^ k := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg y) (by positivity) two_ne_zero).1 ?_
    exact hy.trans_eq (by rw [← hqx]; ring)
  have hl := Complex.norm_qPochhammer_neg_ofReal (x := 1) zero_le_one
    (Nat.cast_nonneg (Nat.card K)) (2 * p + k)
  have hr := Complex.norm_qPochhammer_neg_ofReal (x := x ^ (2 * p)) (by positivity)
    (Nat.cast_nonneg (Nat.card K)) k
  have hsum := sum_submodule_pow_choose_mul_pow (K := K) (V := V) (x ^ k)
  have hcast : ((x ^ (2 * p) : ℝ) : ℂ) = (Nat.card K : ℂ) ^ p := by
    rw [pow_mul, sq, hqx]
    norm_cast
  rw [Complex.ofReal_natCast, hcast] at hr
  simp only [Complex.ofReal_one, Complex.ofReal_natCast, one_mul] at hl
  rw [hl]
  calc _ ≤ ∑ U : Submodule K V, ‖qPochhammer (-(Nat.card K : ℂ) ^ p) (Nat.card K : ℂ) k‖ *
        ((x ^ k) ^ finrank K U * (Nat.card K : ℝ) ^ (finrank K U).choose 2) := by
        refine sum_le_sum fun U _ ↦ ?_
        simp only [Complex.norm_mul, Complex.norm_pow, norm_neg, Complex.norm_natCast]
        gcongr
    _ < _ := by
        simp only [hr, ← mul_sum]
        simp only [mul_comm ((x ^ k) ^ _), hsum, hV]
        simp only [← hqx, mul_comm (x ^ (2 * p))]
        exact prod_mul_prod_lt_prod_one_add_pow hx hp hk

end TauCeti
