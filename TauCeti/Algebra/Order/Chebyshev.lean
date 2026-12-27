/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Monotone.Monovary

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chebyshev and Cauchy–Schwarz inequalities for finite sums

`sq_sum_le_card_mul_sum_sq` bounds the square of a finite sum by the number of terms times the sum
of the squares. Terms equal to zero contribute to neither sum, so only the nonzero terms need to be
counted: `(∑ i ∈ s, f i) ^ 2 ≤ #{i ∈ s | f i ≠ 0} * ∑ i ∈ s, f i ^ 2`
(`sq_sum_le_card_filter_ne_zero_mul_sum_sq`). This is the form used for sums with bounded overlap,
in which every sum has many terms but at most a fixed number of them are nonzero at each point.
Combined with `a b² ≤ (a³ + 2 b³) / 3` for `a, b ≥ 0`, it bounds `|a| (∑ i ∈ s, f i) ^ 2` by
third powers: `|a| (∑ i ∈ s, f i) ^ 2 ≤ #s (#s |a|³ + 2 ∑ i ∈ s, |f i|³) / 3`
(`abs_mul_sq_sum_le`), the pointwise step in bounding `E[|Xᵢ| (∑_{j ∈ N i} Xⱼ)²]` by third
moments.
For a multiset `m` over a linearly ordered semifield, the square of the mean is at most the mean of
the squares: `(m.sum / card m) ^ 2 ≤ (m.map (· ^ 2)).sum / card m`
(`Multiset.sum_div_card_sq_le_sum_sq_div_card`).

For two functions satisfying `MonovaryOn` on a finset, with nonnegative weights on that finset,
the product of their weighted sums is bounded by the weighted sum of their pointwise products
times the total weight (`MonovaryOn.sum_mul_sum_le_sum_mul_sum`). With weights summing to one this
gives `MonovaryOn.sum_mul_sum_le_sum_mul_of_sum_eq_one`.
-/

public section

namespace TauCeti

open Finset
open scoped Finset

variable {ι α : Type*} [Semiring α] [LinearOrder α] [IsStrictOrderedRing α] [ExistsAddOfLE α]

/-- **Cauchy–Schwarz over the nonzero terms.** The square of a sum is at most the number of its
nonzero terms times the sum of the squares. -/
theorem sq_sum_le_card_filter_ne_zero_mul_sum_sq (s : Finset ι) (f : ι → α) :
    (∑ i ∈ s, f i) ^ 2 ≤ #{i ∈ s | f i ≠ 0} * ∑ i ∈ s, f i ^ 2 := by
  rw [← sum_filter_ne_zero, ← sum_filter_of_ne (p := fun i ↦ f i ≠ 0) (s := s)
    (f := fun i ↦ f i ^ 2) fun i _ hi hf ↦ hi (by rw [hf, zero_pow two_ne_zero])]
  exact sq_sum_le_card_mul_sum_sq

/-- **Cauchy–Schwarz bound by third powers.** `|a| (∑ i ∈ s, f i) ^ 2` is at most
`#s (#s |a|³ + 2 ∑ i ∈ s, |f i|³) / 3`, by Cauchy–Schwarz and `a b² ≤ (a³ + 2 b³) / 3` for
`a, b ≥ 0`. -/
theorem abs_mul_sq_sum_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a : K)
    (s : Finset ι) (f : ι → K) :
    |a| * (∑ i ∈ s, f i) ^ 2 ≤ #s * ((#s * |a| ^ 3 + 2 * ∑ i ∈ s, |f i| ^ 3) / 3) := by
  calc |a| * (∑ i ∈ s, f i) ^ 2
      ≤ |a| * (#s * ∑ i ∈ s, f i ^ 2) :=
        mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (abs_nonneg _)
    _ = #s * ∑ i ∈ s, |a| * |f i| ^ 2 := by
        simp only [mul_sum, sq_abs]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ #s * ∑ i ∈ s, (|a| ^ 3 + 2 * |f i| ^ 3) / 3 := by
        gcongr with i
        have := abs_nonneg a
        have := abs_nonneg (f i)
        nlinarith [mul_nonneg (sq_nonneg (|a| - |f i|)) (by linarith : 0 ≤ |a| + 2 * |f i|)]
    _ = _ := by rw [← sum_div, sum_add_distrib, ← mul_sum]; simp

end TauCeti

namespace Multiset

variable {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] [ExistsAddOfLE α]

/-- **Cauchy–Schwarz for the mean of a multiset.** The square of the mean of a multiset is at most
the mean of the squares. This is the multiset form of `sum_div_card_sq_le_sum_sq_div_card`. -/
theorem sum_div_card_sq_le_sum_sq_div_card (m : Multiset α) :
    (m.sum / card m) ^ 2 ≤ (m.map (· ^ 2)).sum / card m := by
  have h₁ : ∑ i ∈ m.toEnumFinset, i.1 = m.sum := by
    simpa using (m.sum_map_eq_sum_toEnumFinset id).symm
  have h₂ : ∑ i ∈ m.toEnumFinset, i.1 ^ 2 = (m.map (· ^ 2)).sum :=
    (m.sum_map_eq_sum_toEnumFinset (· ^ 2)).symm
  simpa only [h₁, h₂, card_toEnumFinset] using
    _root_.sum_div_card_sq_le_sum_sq_div_card (s := m.toEnumFinset) (f := Prod.fst)

end Multiset

variable {ι R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R]
  [IsOrderedCancelAddMonoid R] [ExistsAddOfLE R]

namespace MonovaryOn

open Finset
open scoped Finset

/-- **Weighted Chebyshev inequality.** For similarly ordered functions on `s` and nonnegative
weights, the product of the weighted sums is at most the weighted sum of the pointwise products
times the total weight. -/
theorem sum_mul_sum_le_sum_mul_sum {s : Finset ι} {w a b : ι → R}
    (hab : MonovaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) ≤
      (∑ i ∈ s, w i * (a i * b i)) * ∑ i ∈ s, w i := by
  have hpair (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      a i * b j + a j * b i ≤ a i * b i + a j * b j := by
    rcases lt_trichotomy (b i) (b j) with hij | hij | hij
    · exact mul_add_mul_le_mul_add_mul (hab hi hj hij) hij.le
    · rw [hij]
    · exact mul_add_mul_le_mul_add_mul' (hab hj hi hij) hij.le
  have hweighted (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      (w i * a i) * (w j * b j) + (w j * a j) * (w i * b i) ≤
        (w i * (a i * b i)) * w j + (w j * (a j * b j)) * w i := by
    simpa only [mul_add, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left (hpair i j hi hj) (mul_nonneg (hw i hi) (hw j hj))
  have hs :
      (∑ i ∈ s, ∑ j ∈ s, ((w i * a i) * (w j * b j) + (w j * a j) * (w i * b i))) ≤
        ∑ i ∈ s, ∑ j ∈ s, ((w i * (a i * b i)) * w j + (w j * (a j * b j)) * w i) :=
    sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ hweighted i j hi hj
  have sum_swap (f g : ι → R) :
      (∑ i ∈ s, ∑ j ∈ s, f j * g i) = (∑ i ∈ s, f i) * ∑ j ∈ s, g j := by
    rw [sum_comm, sum_mul_sum]
  simp only [sum_add_distrib, sum_swap, ← sum_mul_sum] at hs
  exact le_of_not_gt fun h ↦ (not_lt_of_ge hs) (add_lt_add h h)

/-- **Weighted Chebyshev inequality for weights summing to one**
(Hardy–Littlewood–Pólya, *Inequalities*, Theorem 43). For similarly ordered functions on `s`
with nonnegative weights, the product of their weighted averages is at most the weighted
average of their pointwise products. -/
theorem sum_mul_sum_le_sum_mul_of_sum_eq_one {s : Finset ι} {w a b : ι → R}
    (hab : MonovaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) ≤ ∑ i ∈ s, w i * (a i * b i) := by
  simpa only [hsum, mul_one] using hab.sum_mul_sum_le_sum_mul_sum hw

end MonovaryOn
