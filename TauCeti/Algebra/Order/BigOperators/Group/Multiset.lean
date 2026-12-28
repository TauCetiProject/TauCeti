/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Powerset

/-!
# Order bounds for multiset sums and products

For a multiset in a lattice-ordered additive commutative group, bounding each element in absolute
value by `B` bounds the absolute value of the sum by `s.card • B`. These are the `Multiset`
counterparts of `Finset.abs_sum_le_card_nsmul`
(`TauCeti/Algebra/Order/BigOperators/Group/Finset.lean`).

For a multiset `D` of elements at most `n` (with `1 ≤ n`) in a linearly ordered commutative monoid
whose product exceeds `n`, maximizing cardinality among submultisets with product at most `n`
yields a nonempty submultiset `S` and an element `q` with `q ::ₘ S ≤ D`, `S.prod ≤ n`, and
`n < q * S.prod` (`Multiset.exists_cons_le_prod_le_and_lt_mul_prod`, and its additive counterpart
`Multiset.exists_cons_le_sum_le_and_lt_add_sum`).

If the elements of a nonempty multiset have weights `f` and are put in order of decreasing `g`, each
`x` between `0` and the total weight lies in the interval of one element
(`Multiset.exists_eq_add_cons_and_eq_sum_map_add`).

## Main results

* `Multiset.abs_sum_le_card_nsmul`: `|s.sum| ≤ s.card • B` when `∀ x ∈ s, |x| ≤ B`.
* `Multiset.abs_sum_map_le_card_nsmul`: mapped variant `|(s.map f).sum| ≤ s.card • B`.
* `Multiset.exists_lt_one_of_prod_lt_one`, `Multiset.exists_neg_of_sum_neg`: in a linearly ordered
  commutative monoid whose operation is monotone, a multiset with product less than `1` (negative
  sum) has an element less than `1` (a negative element).
* `Multiset.exists_cons_le_prod_le_and_lt_mul_prod`,
  `Multiset.exists_cons_le_sum_le_and_lt_add_sum`: maximal submultiset product/sum below a
  threshold `n`.
* `Multiset.sum_map_nonneg`: a sum of nonnegative values is nonnegative.
* `Multiset.exists_eq_add_cons_and_eq_sum_map_add`: in a nonempty multiset, the
  element whose interval contains a given part of the total weight.
-/

public section

namespace Multiset

variable {ι R : Type*} [AddCommGroup R] [Lattice R] [IsOrderedAddMonoid R]

/-- If every element of `s` has absolute value at most `B`, then `|s.sum| ≤ s.card • B`. -/
theorem abs_sum_le_card_nsmul (s : Multiset R) {B : R} (h : ∀ x ∈ s, |x| ≤ B) :
    |s.sum| ≤ s.card • B :=
  -- the triangle inequality `|s.sum| ≤ (s.map abs).sum`, valid in any lattice-ordered group
  (le_sum_of_subadditive abs abs_zero.le abs_add_le s).trans <| by
    simpa using sum_le_card_nsmul (s.map abs) B (by simpa using h)

/-- Mapped form of `Multiset.abs_sum_le_card_nsmul`: if `|f x| ≤ B` for every `x ∈ s`, then
`|(s.map f).sum| ≤ s.card • B`. -/
theorem abs_sum_map_le_card_nsmul (s : Multiset ι) (f : ι → R) {B : R}
    (h : ∀ x ∈ s, |f x| ≤ B) : |(s.map f).sum| ≤ s.card • B := by
  simpa using abs_sum_le_card_nsmul (s.map f) (by simpa using h)

/-- In a linearly ordered commutative monoid whose multiplication is monotone, a multiset with
product less than `1` has an element less than `1`. -/
@[to_additive
/-- In a linearly ordered additive commutative monoid whose addition is monotone, a multiset with
negative sum has a negative element. -/]
theorem exists_lt_one_of_prod_lt_one {M : Type*} [CommMonoid M] [LinearOrder M] [MulLeftMono M]
    {s : Multiset M} (h : s.prod < 1) : ∃ x ∈ s, x < 1 := by
  contrapose! h
  exact one_le_prod_of_one_le h

/-- If a multiset `D` of elements at most `n` (with `1 ≤ n`) in a linearly ordered commutative
monoid has product exceeding `n`, then `D` has a nonempty submultiset `S` with `S.prod ≤ n` and an
element `q` with `q ::ₘ S ≤ D` and `n < q * S.prod`. -/
@[to_additive
/-- If a multiset `D` of elements at most `n` (with `0 ≤ n`) in a linearly ordered additive
commutative monoid has sum exceeding `n`, then `D` has a nonempty submultiset `S` with `S.sum ≤ n`
and an element `q` with `q ::ₘ S ≤ D` and `n < q + S.sum`. -/]
theorem exists_cons_le_prod_le_and_lt_mul_prod {M : Type*} [CommMonoid M] [LinearOrder M]
    {D : Multiset M} {n : M} (hn : 1 ≤ n) (hD : n < D.prod) (hD_le : ∀ q ∈ D, q ≤ n) :
    ∃ S : Multiset M, ∃ q : M, q ::ₘ S ≤ D ∧ S ≠ 0 ∧ S.prod ≤ n ∧ n < q * S.prod := by
  classical
  let C : Finset (Multiset M) := D.powerset.toFinset.filter fun S ↦ S.prod ≤ n
  have hC0 : (0 : Multiset M) ∈ C := by simp [C, Multiset.mem_powerset, Multiset.zero_le, hn]
  obtain ⟨S, hSC, hSmax⟩ := Finset.exists_max_image C Multiset.card ⟨0, hC0⟩
  have hS_le : S ≤ D :=
    Multiset.mem_powerset.1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hSC).1)
  have hS_prod : S.prod ≤ n := (Finset.mem_filter.1 hSC).2
  have hS_ne_D : S ≠ D := by rintro rfl; exact hD.not_ge hS_prod
  obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.1 hS_le
  have hT_ne : T ≠ 0 := by rintro rfl; exact hS_ne_D (by simpa using hT.symm)
  obtain ⟨q, hqT⟩ := Multiset.exists_mem_of_ne_zero hT_ne
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hqT
  have hqS_le : q ::ₘ S ≤ D :=
    Multiset.le_iff_exists_add.2 ⟨T', by rw [hT, Multiset.cons_add, Multiset.add_cons]⟩
  have hqD : q ∈ D := Multiset.mem_of_le hqS_le (Multiset.mem_cons_self q S)
  have hqS_prod : n < (q ::ₘ S).prod := by
    by_contra! hle'
    have := hSmax (q ::ₘ S) (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      (Multiset.mem_powerset.2 hqS_le), hle'⟩)
    exact Nat.not_succ_le_self S.card (by simpa using this)
  have hS_ne : S ≠ 0 := by
    rintro rfl
    rw [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hqS_prod
    exact absurd hqS_prod (hD_le q hqD).not_gt
  exact ⟨S, q, hqS_le, hS_ne, hS_prod, by simpa [Multiset.prod_cons] using hqS_prod⟩

/-- If `f` is nonnegative on `s`, then the sum of its values is nonnegative. -/
theorem sum_map_nonneg {α G : Type*} [AddCommMonoid G] [Preorder G] [AddLeftMono G]
    {s : Multiset α} {f : α → G} (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ (s.map f).sum :=
  sum_nonneg (by simpa using h)

/-- Give the elements of a nonempty multiset `M` weights `f`, and put them in order of decreasing
`g`. Then each `x` between `0` and the total weight is reached inside one element `a`: it is the
weight of the elements before `a` plus a part `c` of the weight of `a`. -/
theorem exists_eq_add_cons_and_eq_sum_map_add {α β G : Type*} [LinearOrder β] [AddCommMonoid G]
    [LinearOrder G] [IsOrderedCancelAddMonoid G] [ExistsAddOfLE G] (f : α → G) (g : α → β)
    {M : Multiset α} (hM : M ≠ 0)
    {x : G} (hx : 0 ≤ x) (hxM : x ≤ (M.map f).sum) :
    ∃ (A B : Multiset α) (a : α) (c : G), M = A + a ::ₘ B ∧ (∀ b ∈ A, g a ≤ g b) ∧
      (∀ b ∈ B, g b ≤ g a) ∧ 0 ≤ c ∧ c ≤ f a ∧ x = (A.map f).sum + c := by
  induction M using Multiset.strongInductionOn generalizing x with
  | ih M ih =>
    obtain ⟨a, ha, hmax⟩ := exists_max_image g hM
    obtain ⟨M', rfl⟩ := exists_cons_of_mem ha
    rw [forall_mem_cons] at hmax
    rcases le_or_gt x (f a) with h | h
    · exact ⟨0, M', a, x, by simp, by simp, hmax.2, hx, h, by simp⟩
    · rw [map_cons, sum_cons] at hxM
      have hM' : M' ≠ 0 := by
        rintro rfl
        exact h.not_ge (by simpa using hxM)
      obtain ⟨y, rfl⟩ := exists_add_of_le h.le
      have hy : 0 ≤ y := (add_le_add_iff_left (f a)).mp (by simpa only [add_zero] using h.le)
      obtain ⟨A, B, b, c, rfl, hA, hB, hc, hcb, hxc⟩ := ih M' (lt_cons_self _ _) hM'
        hy ((add_le_add_iff_left (f a)).mp hxM)
      refine ⟨a ::ₘ A, B, b, c, (cons_add _ _ _).symm,
        forall_mem_cons.2 ⟨hmax.2 b (by simp), hA⟩, hB, hc, hcb, ?_⟩
      rw [map_cons, sum_cons, add_assoc, ← hxc]

end Multiset
