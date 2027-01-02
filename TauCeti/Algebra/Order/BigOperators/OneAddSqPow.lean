/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A product of middle factors of `∏ (1 + (x * x) ^ j)`

For a real `x > 1` and positive naturals `p`, `k`, this file bounds a product of two shorter
runs of the factors `1 + (x * x) ^ j` by a longer run of them. Writing `q = x * x`, the product
`∏_{j < k} (1 + q ^ j * x ^ (2 * p))` consists of the middle `k` factors
`1 + q ^ (p + j)` of `∏_{j < 2 * p + k} (1 + q ^ j)`, and the remaining factors are compared in
pairs with those of `∏_{j < 2 * p} (1 + q ^ j * x ^ k)` by the strict rearrangement inequality.

The factors of the shape `1 + q ^ j * x ^ e` are the norms of the coefficients of a
`q`-Pochhammer symbol, so this strict comparison is what makes the total weight of a Hecke
transfer at a split place strictly smaller than the scalar it transfers by.

## Main results

* `TauCeti.prod_mul_prod_lt_prod_one_add_pow`: the strict product comparison described above.

## References

The statement models `New.SiegelWeil.prod_mul_prod_lt_prod_one_add_pow` from
`src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open Finset

namespace TauCeti

/-- For a real `x > 1` and positive `p`, `k`, write `q = x * x`. The product of
`∏_{j < k} (1 + q ^ j * x ^ (2 * p))` and `∏_{j < 2 * p} (1 + q ^ j * x ^ k)` is strictly less
than `∏_{j < 2 * p + k} (1 + q ^ j)`. The first product consists of the middle `k` factors of
the last, and the remaining factors are compared in pairs. -/
theorem prod_mul_prod_lt_prod_one_add_pow {x : ℝ} (hx : 1 < x) {p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) :
    (∏ j ∈ range k, (1 + (x * x) ^ j * x ^ (2 * p))) *
        ∏ j ∈ range (2 * p), (1 + (x * x) ^ j * x ^ k) <
      ∏ j ∈ range (2 * p + k), (1 + (x * x) ^ j) := by
  -- `positivity` reads `0 < x` from the context to see every factor `1 + (x * x) ^ j * x ^ e`
  -- is positive.
  have _hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
  -- The outer factors are compared in pairs, whose exponents have the same sums; the difference
  -- of the two sides of `pair` is `x ^ (2j) (x ^ k - 1) (x ^ (2p + k) - 1)`.
  have pair (j : ℕ) : (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) <
      (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) := by
    linear_combination x ^ (2 * j) *
      mul_add_mul_lt_mul_add_mul (one_lt_pow₀ hx hk.ne') (one_lt_pow₀ hx (by omega : 2 * p + k ≠ 0))
  have middle (j : ℕ) : (x * x) ^ j * x ^ (2 * p) = (x * x) ^ (p + j) := by ring
  -- Group the outer factors in pairs and set the middle `k` factors aside.
  calc _ = (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) := by
        simp only [middle]
        rw [two_mul, prod_range_add, prod_mul_distrib]
    _ < (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) :=
        mul_lt_mul_of_pos_left (prod_lt_prod_of_nonempty₀ (fun j _ ↦ by positivity)
          (fun j _ ↦ pair j) (nonempty_range_iff.2 hp.ne')) (prod_pos fun j _ ↦ by positivity)
    _ = _ := by rw [show 2 * p + k = p + k + p by ring, prod_range_add, prod_range_add,
          prod_mul_distrib, mul_left_comm, mul_assoc]

end TauCeti
