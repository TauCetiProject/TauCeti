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
gives `MonovaryOn.sum_mul_sum_le_sum_mul_of_sum_eq_one`. For functions satisfying `AntivaryOn` both
inequalities are reversed (`AntivaryOn.sum_mul_sum_le_sum_mul_sum`,
`AntivaryOn.sum_mul_le_sum_mul_sum_of_sum_eq_one`). In either case equality holds exactly when one
of the two functions is constant on the indices of nonzero weight
(`MonovaryOn.sum_mul_sum_eq_sum_mul_sum_iff`, `AntivaryOn.sum_mul_sum_eq_sum_mul_sum_iff`).

These inequalities compare two products of sums over the same index set, and follow from the
comparison of the diagonal terms `f i * g i` and of the symmetrized terms `f i * g j + f j * g i`
for every pair of distinct indices (`Finset.sum_mul_sum_le_sum_mul_sum_of_pairwise`, with strict
form `Finset.sum_mul_sum_lt_sum_mul_sum_of_pairwise`). For the weighted inequalities that
comparison is the binary rearrangement inequality, which over a linear order needs no cancellation
of addition (`TauCeti.mul_add_mul_le_mul_add_mul_of_linearOrder`).

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Theorem 43.
* P. S. Bullen, *Handbook of Means and Their Inequalities*, Chapter II, §5.3, Theorem 4, for the
  reversed inequality and the equality case.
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

section Symmetrization

open Finset

variable {ι R : Type*} [NonUnitalNonAssocSemiring R]

/-- Splitting one index off a product of two sums over the same index set. -/
private theorem sum_insert_mul_sum_insert [DecidableEq ι] {s : Finset ι} {m : ι} (hm : m ∉ s)
    (f g : ι → R) :
    (∑ i ∈ insert m s, f i) * ∑ i ∈ insert m s, g i =
      f m * g m + ∑ i ∈ s, (f m * g i + f i * g m) + (∑ i ∈ s, f i) * ∑ i ∈ s, g i := by
  rw [sum_insert hm, sum_insert hm, sum_add_distrib, ← mul_sum, ← sum_mul, add_mul, mul_add,
    mul_add]
  simp only [add_assoc]

/-- Two products of sums over the same index set compare as soon as their diagonal terms
`f i * g i` compare for every index and their symmetrized terms `f i * g j + f j * g i` compare
for every pair of distinct indices. -/
theorem Finset.sum_mul_sum_le_sum_mul_sum_of_pairwise [Preorder R] [IsOrderedAddMonoid R]
    {s : Finset ι} {f g f' g' : ι → R} (hd : ∀ i ∈ s, f i * g i ≤ f' i * g' i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * g j + f j * g i ≤ f' i * g' j + f' j * g' i) :
    (∑ i ∈ s, f i) * ∑ i ∈ s, g i ≤ (∑ i ∈ s, f' i) * ∑ i ∈ s, g' i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    rw [forall_mem_insert] at hd h
    rw [sum_insert_mul_sum_insert hm, sum_insert_mul_sum_insert hm]
    refine add_le_add (add_le_add hd.1 (sum_le_sum fun i hi ↦ ?_))
      (ih hd.2 fun i hi j hj ↦ h.2 i hi j (mem_insert_of_mem hj))
    exact h.1 i (mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi hm).symm

/-- Strict form of `Finset.sum_mul_sum_le_sum_mul_sum_of_pairwise`: a strict comparison of the
symmetrized terms for one pair of distinct indices suffices. -/
theorem Finset.sum_mul_sum_lt_sum_mul_sum_of_pairwise [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {s : Finset ι} {f g f' g' : ι → R}
    (hd : ∀ i ∈ s, f i * g i ≤ f' i * g' i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * g j + f j * g i ≤ f' i * g' j + f' j * g' i)
    (hlt : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i * g j + f j * g i < f' i * g' j + f' j * g' i) :
    (∑ i ∈ s, f i) * ∑ i ∈ s, g i < (∑ i ∈ s, f' i) * ∑ i ∈ s, g' i := by
  classical
  obtain ⟨m, hm, j, hj, hmj, hlt⟩ := hlt
  have herase {i : ι} (hi : i ∈ s.erase m) : i ∈ s := mem_of_mem_erase hi
  rw [← insert_erase hm, sum_insert_mul_sum_insert (notMem_erase m s),
    sum_insert_mul_sum_insert (notMem_erase m s)]
  refine add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (hd m hm) ?_) ?_
  · exact sum_lt_sum (fun i hi ↦ h m hm i (herase hi) (ne_of_mem_erase hi).symm)
      ⟨j, mem_erase.2 ⟨hmj.symm, hj⟩, hlt⟩
  · exact sum_mul_sum_le_sum_mul_sum_of_pairwise (fun i hi ↦ hd i (herase hi))
      fun i hi j hj ↦ h i (herase hi) j (herase hj)

end Symmetrization

/-- Binary rearrangement inequality over a linearly ordered semiring, without cancellation of
addition. Mathlib's `mul_add_mul_le_mul_add_mul` is the version over a partial order in which
addition reflects the order. -/
theorem TauCeti.mul_add_mul_le_mul_add_mul_of_linearOrder {R : Type*} [Semiring R] [LinearOrder R]
    [AddLeftMono R] [MulPosMono R] [ExistsAddOfLE R] {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) :
    a * d + b * c ≤ a * c + b * d := by
  obtain ⟨e, rfl⟩ := exists_add_of_le hcd
  rcases le_total 0 e with he | he
  · rw [mul_add, mul_add, add_right_comm, ← add_assoc]
    gcongr
  · -- A nonpositive increment leaves `c` unchanged.
    rw [← hcd.antisymm (add_le_of_nonpos_right he)]

section WeightedChebyshev

open Finset
open scoped Finset

variable {ι R : Type*} [CommSemiring R]

/-- The diagonal terms of `(∑ w a) (∑ w b)` and `(∑ w a b) (∑ w)` agree. -/
private theorem weighted_diag_term (w a b : ι → R) (i : ι) :
    (w i * a i) * (w i * b i) = (w i * (a i * b i)) * w i := by
  ring

/-- Factor the weights out of the symmetrized terms of `(∑ w a) (∑ w b)`. -/
private theorem weighted_cross_add (w a b : ι → R) (i j : ι) :
    (w i * a i) * (w j * b j) + (w j * a j) * (w i * b i) =
      (w i * w j) * (a i * b j + a j * b i) := by
  ring

/-- Factor the weights out of the symmetrized terms of `(∑ w a b) (∑ w)`. -/
private theorem weighted_diag_add (w a b : ι → R) (i j : ι) :
    (w i * (a i * b i)) * w j + (w j * (a j * b j)) * w i =
      (w i * w j) * (a i * b i + a j * b j) := by
  ring

/-- If `a` is constant where the weights are nonzero, the weighted Chebyshev inequality is an
equality. -/
private theorem weighted_sum_mul_sum_eq {s : Finset ι} {w a : ι → R} (b : ι → R) {c : R}
    (ha : ∀ i ∈ s, w i ≠ 0 → a i = c) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) =
      (∑ i ∈ s, w i * (a i * b i)) * ∑ i ∈ s, w i := by
  have hwa : ∀ i ∈ s, w i * a i = w i * c := fun i hi ↦ by
    rcases eq_or_ne (w i) 0 with h0 | h0
    · simp [h0]
    · rw [ha i hi h0]
  have hwab : ∀ i ∈ s, w i * (a i * b i) = c * (w i * b i) := fun i hi ↦ by
    rw [← mul_assoc, hwa i hi]; ring
  rw [sum_congr rfl hwa, sum_congr rfl hwab, ← sum_mul, ← mul_sum]
  ring

/-- The equality case of the weighted Chebyshev inequality, for both orderings: it is enough that
two indices of nonzero weight at which both `a` and `b` differ exclude equality. -/
private theorem weighted_sum_mul_sum_eq_iff {s : Finset ι} {w a b : ι → R}
    (h : ∀ i ∈ s, ∀ j ∈ s, w i ≠ 0 → w j ≠ 0 → a i ≠ a j → b i ≠ b j →
      (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) ≠
        (∑ i ∈ s, w i * (a i * b i)) * ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) =
        (∑ i ∈ s, w i * (a i * b i)) * ∑ i ∈ s, w i ↔
      (∃ c, ∀ i ∈ s, w i ≠ 0 → a i = c) ∨ ∃ c, ∀ i ∈ s, w i ≠ 0 → b i = c := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · -- If `a i ≠ a j`, then `b i = b j`, and no third index `k` can have `b k ≠ b i`: it would
    -- have `a k = a i` and `a k = a j`.
    by_contra! ⟨ha, hb⟩
    obtain ⟨i, hi, hwi, -⟩ := ha 0
    obtain ⟨j, hj, hwj, haj⟩ := ha (a i)
    obtain ⟨k, hk, hwk, hbk⟩ := hb (b i)
    have hbj : b j = b i := by
      by_contra hne
      exact h j hj i hi hwj hwi haj hne heq
    have haki : a k = a i := by
      by_contra hne
      exact h k hk i hi hwk hwi hne hbk heq
    have hakj : a k = a j := by
      by_contra hne
      exact h k hk j hj hwk hwj hne (hbj ▸ hbk) heq
    exact haj (hakj ▸ haki)
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact weighted_sum_mul_sum_eq b hc
    · rw [mul_comm, weighted_sum_mul_sum_eq a hc]
      simp only [mul_comm (a _)]

variable [LinearOrder R] [ExistsAddOfLE R]

section IsOrderedRing

variable [IsOrderedRing R]

/-- The symmetrized terms of the weighted Chebyshev inequality compare for every pair of indices. -/
private theorem MonovaryOn.weighted_pair_le {s : Finset ι} {w a b : ι → R}
    (hab : MonovaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i) {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) :
    (w i * a i) * (w j * b j) + (w j * a j) * (w i * b i) ≤
      (w i * (a i * b i)) * w j + (w j * (a j * b j)) * w i := by
  rw [weighted_cross_add, weighted_diag_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i hi) (hw j hj))
  rcases lt_trichotomy (b i) (b j) with hij | hij | hij
  · exact TauCeti.mul_add_mul_le_mul_add_mul_of_linearOrder (hab hi hj hij) hij.le
  · rw [hij]
  · rw [add_comm (a i * b j), add_comm (a i * b i)]
    exact TauCeti.mul_add_mul_le_mul_add_mul_of_linearOrder (hab hj hi hij) hij.le

/-- The symmetrized terms of the weighted Chebyshev inequality for oppositely ordered functions
compare for every pair of indices. -/
private theorem AntivaryOn.weighted_pair_le {s : Finset ι} {w a b : ι → R}
    (hab : AntivaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i) {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) :
    (w i * (a i * b i)) * w j + (w j * (a j * b j)) * w i ≤
      (w i * a i) * (w j * b j) + (w j * a j) * (w i * b i) := by
  rw [weighted_cross_add, weighted_diag_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i hi) (hw j hj))
  rcases lt_trichotomy (b i) (b j) with hij | hij | hij
  · rw [add_comm (a i * b i), add_comm (a i * b j)]
    exact TauCeti.mul_add_mul_le_mul_add_mul_of_linearOrder (hab hi hj hij) hij.le
  · rw [hij]
  · exact TauCeti.mul_add_mul_le_mul_add_mul_of_linearOrder (hab hj hi hij) hij.le

namespace MonovaryOn

/-- **Weighted Chebyshev inequality.** For similarly ordered functions on `s` and nonnegative
weights, the product of the weighted sums is at most the weighted sum of the pointwise products
times the total weight. -/
theorem sum_mul_sum_le_sum_mul_sum {s : Finset ι} {w a b : ι → R}
    (hab : MonovaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) ≤
      (∑ i ∈ s, w i * (a i * b i)) * ∑ i ∈ s, w i :=
  sum_mul_sum_le_sum_mul_sum_of_pairwise (fun i _ ↦ (weighted_diag_term w a b i).le)
    fun _ hi _ hj _ ↦ hab.weighted_pair_le hw hi hj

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

namespace AntivaryOn

/-- **Weighted Chebyshev inequality for oppositely ordered functions.** For oppositely ordered
functions on `s` and nonnegative weights, the weighted sum of the pointwise products times the
total weight is at most the product of the weighted sums. -/
theorem sum_mul_sum_le_sum_mul_sum {s : Finset ι} {w a b : ι → R}
    (hab : AntivaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (a i * b i)) * ∑ i ∈ s, w i ≤
      (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) :=
  sum_mul_sum_le_sum_mul_sum_of_pairwise (fun i _ ↦ (weighted_diag_term w a b i).ge)
    fun _ hi _ hj _ ↦ hab.weighted_pair_le hw hi hj

/-- **Weighted Chebyshev inequality for oppositely ordered functions and weights summing to one.**
For oppositely ordered functions on `s` with nonnegative weights, the weighted average of their
pointwise products is at most the product of their weighted averages. -/
theorem sum_mul_le_sum_mul_sum_of_sum_eq_one {s : Finset ι} {w a b : ι → R}
    (hab : AntivaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (a i * b i) ≤ (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) := by
  simpa only [hsum, mul_one] using hab.sum_mul_sum_le_sum_mul_sum hw

end AntivaryOn

end IsOrderedRing

section IsStrictOrderedRing

variable [IsStrictOrderedRing R]

/-- **Equality case of the weighted Chebyshev inequality.** For similarly ordered functions on `s`
and nonnegative weights, the product of the weighted sums equals the weighted sum of the pointwise
products times the total weight exactly when one of the two functions is constant on the indices
of nonzero weight. -/
theorem MonovaryOn.sum_mul_sum_eq_sum_mul_sum_iff {s : Finset ι} {w a b : ι → R}
    (hab : MonovaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) =
        (∑ i ∈ s, w i * (a i * b i)) * ∑ i ∈ s, w i ↔
      (∃ c, ∀ i ∈ s, w i ≠ 0 → a i = c) ∨ ∃ c, ∀ i ∈ s, w i ≠ 0 → b i = c := by
  refine weighted_sum_mul_sum_eq_iff fun i hi j hj hwi hwj ha hb ↦ ne_of_lt <|
    sum_mul_sum_lt_sum_mul_sum_of_pairwise (fun i _ ↦ (weighted_diag_term w a b i).le)
      (fun _ hi _ hj _ ↦ hab.weighted_pair_le hw hi hj)
      ⟨i, hi, j, hj, fun hij ↦ ha (congrArg a hij), ?_⟩
  rw [weighted_cross_add, weighted_diag_add]
  refine mul_lt_mul_of_pos_left ?_
    (mul_pos ((hw i hi).lt_of_ne' hwi) ((hw j hj).lt_of_ne' hwj))
  rcases hb.lt_or_gt with hij | hij
  · exact mul_add_mul_lt_mul_add_mul ((hab hi hj hij).lt_of_ne ha) hij
  · exact mul_add_mul_lt_mul_add_mul' ((hab hj hi hij).lt_of_ne' ha) hij

/-- **Equality case of the weighted Chebyshev inequality for oppositely ordered functions.** For
oppositely ordered functions on `s` and nonnegative weights, the product of the weighted sums
equals the weighted sum of the pointwise products times the total weight exactly when one of the
two functions is constant on the indices of nonzero weight. -/
theorem AntivaryOn.sum_mul_sum_eq_sum_mul_sum_iff {s : Finset ι} {w a b : ι → R}
    (hab : AntivaryOn a b (s : Set ι)) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) =
        (∑ i ∈ s, w i * (a i * b i)) * ∑ i ∈ s, w i ↔
      (∃ c, ∀ i ∈ s, w i ≠ 0 → a i = c) ∨ ∃ c, ∀ i ∈ s, w i ≠ 0 → b i = c := by
  refine weighted_sum_mul_sum_eq_iff fun i hi j hj hwi hwj ha hb ↦ ne_of_gt <|
    sum_mul_sum_lt_sum_mul_sum_of_pairwise (fun i _ ↦ (weighted_diag_term w a b i).ge)
      (fun _ hi _ hj _ ↦ hab.weighted_pair_le hw hi hj)
      ⟨i, hi, j, hj, fun hij ↦ ha (congrArg a hij), ?_⟩
  rw [weighted_cross_add, weighted_diag_add]
  refine mul_lt_mul_of_pos_left ?_
    (mul_pos ((hw i hi).lt_of_ne' hwi) ((hw j hj).lt_of_ne' hwj))
  rcases hb.lt_or_gt with hij | hij
  · exact mul_add_mul_lt_mul_add_mul' ((hab hi hj hij).lt_of_ne' ha) hij
  · exact mul_add_mul_lt_mul_add_mul ((hab hj hi hij).lt_of_ne ha) hij

end IsStrictOrderedRing

end WeightedChebyshev
