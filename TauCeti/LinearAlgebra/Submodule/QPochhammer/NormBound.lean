/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import TauCeti.LinearAlgebra.Submodule.QPochhammer
import Mathlib.Analysis.Real.Sqrt
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Complex

/-!
# A strict bound for weighted sums over the subspaces of a finite vector space

Let `K` be a finite division ring with `q = Nat.card K` elements and `V` a `K`-vector space of
dimension `2 * p`. For `y : ℂ` with `‖y‖ ^ 2 = q ^ k`, weight each subspace `U` of `V` by
`(-q ^ p; q)_k * (-y) ^ dim U * q ^ (dim U).choose 2`. If `p` and `k` are positive, the total norm
of these weights is strictly less than `‖(-1; q)_(2 * p + k)‖ = ∏ j < 2 * p + k, (1 + q ^ j)`
(`TauCeti.sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt`). This is the hypothesis
on the total weight in the maximum principle `TauCeti.nonpos_of_mul_le_sum`.

By the `q`-binomial theorem over subspaces, the total norm is a product, and with `x = √q` the
bound reduces to an inequality of products of factors `1 + x ^ n`
(`TauCeti.prod_mul_prod_lt_prod_one_add_pow`).

## Main results

* `TauCeti.prod_mul_prod_lt_prod_one_add_pow`: in a strictly ordered ring, for `x > 1` and
  positive `p`, `k`, `∏ j < k, (1 + (x * x) ^ j * x ^ (2 * p)) *
  ∏ j < 2 * p, (1 + (x * x) ^ j * x ^ k) < ∏ j < 2 * p + k, (1 + (x * x) ^ j)`.
* `TauCeti.sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt`: the strict bound on the
  total norm of the weights.
* `Complex.norm_qPochhammer_neg_ofReal`, in `TauCeti.Analysis.SpecialFunctions.QPochhammer.Complex`:
  for real `x, q ≥ 0`, `‖(-x; q)_n‖ = ∏ i < n, (1 + x * q ^ i)`.

## Provenance

Adapted from `New.SiegelWeil.prod_mul_prod_lt_prod_one_add_pow`,
`New.SiegelWeil.norm_qPochhammer_neg` (for `Complex.norm_qPochhammer_neg_ofReal`),
`New.SiegelWeil.norm_transferWeight` and `New.SiegelWeil.sum_norm_transferWeight_lt` in
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the weights are written out explicitly rather
than through Hecke operators at a place.
-/

public section

open Finset Module

namespace TauCeti

/-- In a strictly ordered ring, for `x > 1` and positive `p`, `k`, the product of
`∏ j < k, (1 + (x * x) ^ j * x ^ (2 * p))` and `∏ j < 2 * p, (1 + (x * x) ^ j * x ^ k)` is less
than `∏ j < 2 * p + k, (1 + (x * x) ^ j)`. -/
theorem prod_mul_prod_lt_prod_one_add_pow {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {x : R} (hx : 1 < x) {p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) :
    (∏ j ∈ range k, (1 + (x * x) ^ j * x ^ (2 * p))) *
        ∏ j ∈ range (2 * p), (1 + (x * x) ^ j * x ^ k) <
      ∏ j ∈ range (2 * p + k), (1 + (x * x) ^ j) := by
  -- The first product is the middle `k` factors of the right side. The outer factors are compared
  -- in pairs with equal exponent sums; the difference of the two sides of `pair` is
  -- `x ^ (2j) (x ^ k - 1) (x ^ (2p + k) - 1)`.
  have pair (j : ℕ) : (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) <
      (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) := by
    linear_combination x ^ (2 * j) * mul_add_mul_lt_mul_add_mul (one_lt_pow₀ hx hk.ne')
      (one_lt_pow₀ hx (by omega : 2 * p + k ≠ 0))
  have middle (j : ℕ) : (x * x) ^ j * x ^ (2 * p) = (x * x) ^ (p + j) := by ring
  calc _ = (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) := by
        simp only [middle]
        rw [two_mul, prod_range_add, prod_mul_distrib]
    _ < (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) :=
        mul_lt_mul_of_pos_left (prod_lt_prod_of_nonempty₀ (fun j _ ↦ by positivity)
          (fun j _ ↦ pair j) (nonempty_range_iff.2 hp.ne')) (by positivity)
    _ = _ := by rw [show 2 * p + k = p + k + p by ring, prod_range_add, prod_range_add,
          prod_mul_distrib, mul_left_comm, mul_assoc]

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

/-- Let `V` have dimension `2 * p` over a finite division ring `K` with `q = Nat.card K` elements,
let `p` and `k` be positive and `y : ℂ` with `‖y‖ ^ 2 = q ^ k`. Then the weights
`(-q ^ p; q)_k * ((-y) ^ dim U * q ^ (dim U).choose 2)` of the subspaces `U` of `V` have total norm
less than `‖(-1; q)_(2 * p + k)‖`. -/
theorem sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt [Fintype (Submodule K V)]
    {p k : ℕ}
    (hV : finrank K V = 2 * p) (hp : 0 < p) (hk : 0 < k) {y : ℂ}
    (hy : ‖y‖ ^ 2 = (Nat.card K : ℝ) ^ k) :
    ∑ U : Submodule K V, ‖qPochhammer (-(Nat.card K : ℂ) ^ p) (Nat.card K : ℂ) k *
        ((-y) ^ finrank K U * (Nat.card K : ℂ) ^ (finrank K U).choose 2)‖ <
      ‖qPochhammer (-1 : ℂ) (Nat.card K : ℂ) (2 * p + k)‖ := by
  -- With `x = √q`, both sides are products by the `q`-binomial theorem, and `‖y‖ = x ^ k`.
  obtain ⟨x, hqx, hx⟩ : ∃ x : ℝ, x * x = Nat.card K ∧ 1 < x :=
    ⟨_, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Real.lt_sqrt_of_sq_lt (by simpa using Finite.one_lt_card (α := K))⟩
  have hxk : ‖y‖ = x ^ k := by
    refine (pow_left_inj₀ (norm_nonneg y) (by positivity) two_ne_zero).1 ?_
    rw [hy, ← hqx]
    ring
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
  simp only [Complex.norm_mul, Complex.norm_pow, norm_neg, Complex.norm_natCast, hxk, hr,
    ← mul_sum]
  simp only [mul_comm ((x ^ k) ^ _), hsum, hV]
  simp only [← hqx, mul_comm (x ^ (2 * p))]
  exact prod_mul_prod_lt_prod_one_add_pow hx hp hk

end TauCeti
