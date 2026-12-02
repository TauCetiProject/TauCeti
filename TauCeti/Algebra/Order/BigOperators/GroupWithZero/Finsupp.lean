/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Shrinking the bases of a monomial weight

For an exponent `n : σ →₀ ℕ` and bases `c : σ → K`, the monomial weight is
`n.prod (c · ^ ·) = ∏ cⱼ ^ nⱼ`. `Finsupp.prod_pow_le_prod_pow_mul` shows that shrinking the
bases from `c` to `c'` with `0 ≤ c' ≤ c` gives a weight at most the old one times the factor
`(c'ᵢ / cᵢ) ^ nᵢ` of any one variable `i` with `0 < cᵢ`. Only the multiplicative structure is
used, so the bases may lie in an ordered semifield such as `ℝ` or `ℝ≥0`, or in a linearly ordered
commutative group with zero such as the value group of a valuation.
-/

public section

namespace Finsupp

/-- Decreasing the bases `c` of a monomial weight to `c'`, the weight of an exponent `n` is at most
the old weight times the factor `(c'ᵢ / cᵢ) ^ nᵢ` coming from the variable `i`. -/
theorem prod_pow_le_prod_pow_mul {σ K : Type*} [CommGroupWithZero K] [Preorder K]
    [ZeroLEOneClass K] [PosMulMono K] {c c' : σ → K} {i : σ} (hc' : ∀ j, 0 ≤ c' j)
    (hle : ∀ j, c' j ≤ c j) (hi : 0 < c i) (n : σ →₀ ℕ) :
    n.prod (c' · ^ ·) ≤ n.prod (c · ^ ·) * (c' i / c i) ^ n i := by
  classical
  have := posMulMono_iff_mulPosMono.1 ‹PosMulMono K›
  calc n.prod (c' · ^ ·)
      ≤ n.prod fun j k ↦ c j ^ k * (if j = i then (c' i / c i) ^ k else 1) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hc' j) _) fun j _ ↦ ?_
        dsimp only
        split_ifs with h
        · subst h
          rw [← mul_pow, mul_div_cancel₀ _ hi.ne']
        · rw [mul_one]
          exact pow_le_pow_left₀ (hc' j) (hle j) _
    _ = n.prod (c · ^ ·) * (c' i / c i) ^ n i := by
        rw [Finsupp.prod_mul]
        congr 1
        simp only [Finsupp.prod, Finset.prod_ite_eq', Finsupp.mem_support_iff]
        split_ifs with h
        · rfl
        · rw [not_not.1 h, pow_zero]

end Finsupp
