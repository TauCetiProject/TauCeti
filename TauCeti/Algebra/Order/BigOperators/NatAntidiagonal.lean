/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Comparing sums over the antidiagonals of `ℕ × ℕ`

The coefficients of a product `(∑ cⱼ tʲ)(∑ a_q t^q)` of generating functions are the sums
`∑_{j + q = n} cⱼ a_q` over antidiagonals. If `c` vanishes from `k` on and `a` vanishes from `l` on,
then the sum of all coefficients is `(∑_{j < k} cⱼ)(∑_{q < l} a_q)`, so for `c ≥ 0` it is monotone
in the total sum of `a`. `Finset.Nat.sum_range_add_sum_antidiagonal_mul_le` states this for a second
sequence `b ≥ 0` that need not vanish from `l` on.
-/

public section

namespace Finset.Nat

/-- **Comparison of truncated Cauchy products.** Let `c` and `b` be nonnegative sequences in an
ordered semiring. If `c` vanishes from `k` on, `a` vanishes from `l` on, and
`∑_{q < l} a q ≤ ∑_{q < l} b q`, then the sum of `c i * a j` over `i + j < k + l` is at most that of
`c i * b j`. -/
theorem sum_range_add_sum_antidiagonal_mul_le {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {k l : ℕ} {a b c : ℕ → R} (hc : ∀ i, 0 ≤ c i) (hb : ∀ j, 0 ≤ b j)
    (hck : ∀ i, k ≤ i → c i = 0) (hal : ∀ j, l ≤ j → a j = 0)
    (h : ∑ j ∈ range l, a j ≤ ∑ j ∈ range l, b j) :
    ∑ n ∈ range (k + l), ∑ x ∈ antidiagonal n, c x.1 * a x.2 ≤
      ∑ n ∈ range (k + l), ∑ x ∈ antidiagonal n, c x.1 * b x.2 := by
  -- Both sides are compared through the truncation of `b` below `l`.
  calc
    _ = (∑ i ∈ range k, c i) * ∑ j ∈ range l, a j := by
      rw [TauCeti.sum_range_add_antidiagonal_of_support k l _ fun i j hij ↦ hij.elim
        (fun hi ↦ by rw [hck i hi, zero_mul]) fun hj ↦ by rw [hal j hj, mul_zero], sum_mul_sum]
    _ ≤ (∑ i ∈ range k, c i) * ∑ j ∈ range l, b j :=
      mul_le_mul_of_nonneg_left h (sum_nonneg fun i _ ↦ hc i)
    _ = ∑ n ∈ range (k + l), ∑ x ∈ antidiagonal n, c x.1 * if x.2 < l then b x.2 else 0 := by
      rw [TauCeti.sum_range_add_antidiagonal_of_support k l _ fun i j hij ↦ hij.elim
        (fun hi ↦ by rw [hck i hi, zero_mul]) fun hj ↦ by rw [ite_eq_right hj.not_gt, mul_zero],
        sum_mul_sum]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ by rw [ite_eq_left (mem_range.1 hj)]
    _ ≤ _ := by
      refine sum_le_sum fun _ _ ↦ sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hc _)
      split_ifs
      exacts [le_rfl, hb _]

end Finset.Nat
