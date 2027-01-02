/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Logic.Equiv.Basic
import TauCeti.Order.MinMax
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# Sums and products over pairs

A sum of `F : l × l → M` over all ordered pairs, for `l` a finite linear order, can be folded onto
the increasing pairs by adding each term to its transpose. When `F` vanishes on the diagonal the
diagonal contributes nothing and the fold is exact, which is
`TauCeti.sum_univ_prod_eq_sum_lt_add_swap`.

This is the shape a sum indexed by unordered pairs takes once the linear order is used to name each
pair by its increasing representative. It is what lets an antisymmetric summand, for which the two
terms of a transposed pair combine, be summed over pairs rather than over ordered pairs.

For a symmetric summand the increasing representative carries no information beyond the unordered
pair, so a product `∏_{i<j} f i j` over the increasing pairs is unchanged when the indices are
permuted, which is `TauCeti.prod_prod_Ioi_comp_perm`. This is the symmetric counterpart of
Mathlib's `Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod`, where an antisymmetric summand picks up the
sign of the permutation.

The strictly increasing pairs `FinStrictUpper n` of `Fin n` are the strictly upper positions
`StrictUpper` of the matrix indexed by `ℕ` with column below `n`
(`TauCeti.finStrictUpperEquivSubtype`). Listing these positions column by column enumerates them
by `ℕ`, and the positions of `Fin n` form the initial segment of length `n.choose 2`.

## Main results

* `TauCeti.sum_fin_product_eq_sum_antidiagonal`: a sum over the pairs of `Fin n × Fin n` with
  coordinate sum `d < n`, as a sum over the antidiagonal `antidiagonal d` in `ℕ × ℕ`.
* `TauCeti.sum_finStrictUpper_eq_sum_range_sum_Ico`: a sum over the strictly increasing pairs of
  `Fin n` as the iterated sum over `i < n` and `i < j < n`.
* `TauCeti.sum_symmetric_pairs`: a symmetric double sum is its diagonal plus twice the sum
  over strictly increasing pairs.
* `Finset.sum_product_self_eq_sum_diag_add_sum_lt_add_swap`: a sum over the ordered pairs of a
  finite set as its diagonal plus a sum over the increasing pairs of the term plus its transpose;
  `TauCeti.sum_univ_prod_eq_sum_diag_add_sum_lt_add_swap` is the case of all ordered pairs.
* `TauCeti.sum_finTwoArrow_eq_sum_diag_add_sum_lt_add_swap`: the same split for a sum over the
  words `Fin 2 → l` of length two.
* `TauCeti.sum_univ_prod_eq_sum_lt_add_swap`: a sum over all ordered pairs of a function vanishing
  on the diagonal, as a sum over the increasing pairs of the term plus its transpose.
* `Finset.sum_offDiag_eq_sum_lt_add_swap`: the same fold for a sum over the off-diagonal pairs
  of a finite set, with arbitrary values on the diagonal.
* `Finset.sum_sum_filter_ne_max_eq`: the sum of `g (max a₁ a₂)` over the ordered pairs of
  distinct elements of `s` is `2 • ∑ a ∈ s, #{b ∈ s | b < a} • g a`.
* `Finset.sum_sum_filter_ne_eq_two_nsmul_sum_sum_filter_lt`: a function symmetric on `s` sums over
  the ordered pairs of distinct elements of `s` to twice its sum over the increasing pairs.
* `TauCeti.sum_mul_sum_erase_eq_sum_sum_Ioi`: an off-diagonal pairing against an antisymmetric
  kernel, folded onto the strictly increasing pairs `i < j`.
* `TauCeti.prod_prod_Ioi_comp_perm`: a product of a symmetric function over the increasing pairs is
  invariant under permuting the indices.
* `Finset.prod_prod_Ici_eq_prod_prod_Ioi_mul_prod_diag`: a product over weakly increasing
  pairs separates into the strictly increasing pairs and the diagonal.
* `Finset.prod_prod_Ioi_mul`: in the product over unordered pairs `i < j`, every factor `a i`
  occurs `Fintype.card ι - 1` times (`Finset.sum_sum_Ioi_add` additively).
* `Finset.sum_sum_Ioi_add_eq_card_sub_one_mul`: the additive form in a ring, with the factor
  `(Fintype.card ι : R) - 1` subtracted in the ring.
* `Finset.prod_product_mul_pow` and `Finset.sum_product_nsmul_add`: over `s ×ˢ s`, a product of
  powers `(f ab.1 * f ab.2) ^ d ab` collects each factor `f a` with exponent equal to the sum of
  row and column weights `d (a, b) + d (b, a)`.
* `Finset.prod_prod_Iio_eq_prod_prod_Ioi`: transposes a double product from strictly decreasing to
  strictly increasing index pairs (`Finset.sum_sum_Iio_eq_sum_sum_Ioi` additively).
* `Finset.prod_erase_univ_eq_prod_Ioi_mul_prod_Iio`: splits the product over `univ.erase i` into
  the indices above `i` and below `i` (`Finset.sum_erase_univ_eq_sum_Ioi_add_sum_Iio` additively).
* `Finset.sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi`: a symmetric double sum over the
  off-diagonal pairs is twice its sum over the strictly increasing pairs.
* `Finset.sum_mul_sum_Ioi_sub_sum_Iio`: folds a weighted antisymmetric difference of upper and
  lower sums onto strictly increasing index pairs.
* `Finset.prod_prod_filter_lt_insert_of_forall_lt`: inserting a new largest element into `s` adds
  to the product over the increasing pairs only the factors pairing it with the old elements.
* `Finset.exists_prod_lt_comp_swap`, `Finset.prod_lt_comp_swap_mul` and
  `Finset.prod_lt_comp_swap`: exchanging adjacent indices in a product over the increasing pairs of
  `s` replaces only their mutual factor; the additive forms are `Finset.exists_sum_lt_comp_swap`,
  `Finset.sum_lt_comp_swap_add` and `Finset.sum_lt_comp_swap`.
* `Finset.sum_mul_sum_eq_sum_add_sum_filter_lt`: expands a product of two sums over the same
  finite set into the diagonal terms and the strictly increasing pairs.
* `TauCeti.prod_prod_Ioi_eq_of_two`: separates the first pair and its cross terms from a product
  over the increasing pairs of a finite ordinal.
* `TauCeti.prod_prod_Ioi_three` and `TauCeti.prod_prod_Ioi_four`: the products over the increasing
  pairs of `Fin 3` and of `Fin 4`, written out.
* `TauCeti.prod_prod_Ioi_snoc` and `TauCeti.sum_sum_Ioi_snoc`: split the pair product (sum) of a
  tuple with a final entry.
* `TauCeti.prod_prod_Ioi_append`: the pair product of appended tuples splits into the pair
  products of each tuple and their cross terms.
* `TauCeti.prod_prod_Ioi_append_of_mul`: the cross term for a bimultiplicative pairing
  is the pairing of the products.
* `TauCeti.sum_sum_Ioi_append_of_mul`: the same for a pairing turning products into sums.
* `TauCeti.prod_prod_Ioi_scale`: scaling all entries of a pair product for a symmetric
  bimultiplicative pairing.
* `TauCeti.finStrictUpperSuccEquiv`: splits the strictly upper positions into the first row
  and the trailing strictly upper positions.
* `TauCeti.strictUpperEquivNat`: the column-order enumeration `StrictUpper ≃ ℕ`, sending `(i, j)`
  to `j.choose 2 + i`; its restriction `TauCeti.finStrictUpperEquiv` to `FinStrictUpper n` has
  range `Fin (n.choose 2)`, so `FinStrictUpper n` has `n.choose 2` elements
  (`TauCeti.card_finStrictUpper`). Adding the `n` diagonal pairs gives
  `2 * Fintype.card (Fin n ⊕ FinStrictUpper n) = n * (n + 1)`
  (`TauCeti.two_mul_card_fin_sum_finStrictUpper`).
* `TauCeti.sum_finStrictUpper_eq_sum_range`: a sum over `FinStrictUpper n` as a sum over the first
  `n.choose 2` positions of the column enumeration.
-/

public section

namespace Finset

/-- A product over weakly increasing pairs splits into the strictly increasing pairs and the
diagonal. -/
theorem prod_prod_Ici_eq_prod_prod_Ioi_mul_prod_diag
    {ι M : Type*} [PartialOrder ι] [LocallyFiniteOrderTop ι] [CommMonoid M] (s : Finset ι)
    (f : ι → ι → M) :
    (∏ i ∈ s, ∏ j ∈ Ici i, f i j) = (∏ i ∈ s, ∏ j ∈ Ioi i, f i j) * ∏ i ∈ s, f i i := by
  simp_rw [← prod_Ioi_mul_eq_prod_Ici]
  exact prod_mul_distrib

/-- In the product over unordered pairs of indices, every entry occurs `Fintype.card ι - 1`
times. -/
@[to_additive /-- In the sum over unordered pairs of indices, every entry occurs
`Fintype.card ι - 1` times. -/]
theorem prod_prod_Ioi_mul {ι M : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]
    [CommMonoid M] (a : ι → M) :
    (∏ i, ∏ j ∈ Ioi i, a i * a j) = (∏ i, a i) ^ (Fintype.card ι - 1) := by
  let _ : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic ι (fun x ↦ univ.filter (· ≤ x)) (by simp)
  rw [prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun _ j ↦ a j)]
  simp [card_compl, ← prod_pow]

/-- Summing `a i + a j` over the pairs `i < j` counts each `a i` once for each of the other
indices. This is `Finset.sum_sum_Ioi_add` with the number of other indices written as
`(Fintype.card ι : R) - 1` in the ring, which also holds when `ι` is empty. -/
theorem sum_sum_Ioi_add_eq_card_sub_one_mul {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] [NonAssocRing R] (a : ι → R) :
    ∑ i, ∑ j ∈ Ioi i, (a i + a j) = ((Fintype.card ι : R) - 1) * ∑ i, a i := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · rw [sum_sum_Ioi_add, nsmul_eq_mul, Nat.cast_pred Fintype.card_pos]

/-- Over `s ×ˢ s`, a product of natural powers `(f ab.1 * f ab.2) ^ d ab` collects each factor
`f a` with exponent equal to the sum of row and column weights `d (a, b) + d (b, a)` over
`b ∈ s`. -/
@[to_additive sum_product_nsmul_add /-- Over `s ×ˢ s`, a sum of natural multiples
`d ab • (f ab.1 + f ab.2)` collects each term `f a` with multiplicity equal to the sum of row and
column weights `d (a, b) + d (b, a)` over `b ∈ s`. -/]
theorem prod_product_mul_pow {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M)
    (d : ι × ι → ℕ) :
    ∏ ab ∈ s ×ˢ s, (f ab.1 * f ab.2) ^ d ab =
      ∏ a ∈ s, f a ^ ∑ b ∈ s, (d (a, b) + d (b, a)) := by
  simp_rw [mul_pow, prod_mul_distrib]
  rw [prod_product, prod_product_right]
  simp_rw [prod_pow_eq_pow_sum, ← prod_mul_distrib, ← pow_add, sum_add_distrib]

/-- Transposing a double product from strictly decreasing to strictly increasing index pairs. -/
@[to_additive /-- Transposing a double sum from strictly decreasing to strictly increasing index
pairs. -/]
theorem prod_prod_Iio_eq_prod_prod_Ioi {ι M : Type*} [Fintype ι] [Preorder ι]
    [LocallyFiniteOrderBot ι] [LocallyFiniteOrderTop ι] [CommMonoid M] (f : ι → ι → M) :
    (∏ i, ∏ j ∈ Iio i, f i j) = ∏ i, ∏ j ∈ Ioi i, f j i := by
  rw [prod_sigma', prod_sigma']
  exact prod_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
    (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Splitting the product over all indices other than `i` into the indices above `i` and below
`i`. -/
@[to_additive /-- Splitting the sum over all indices other than `i` into the indices above `i` and
below `i`. -/]
theorem prod_erase_univ_eq_prod_Ioi_mul_prod_Iio {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [LocallyFiniteOrderTop ι] [CommMonoid M] (i : ι) (f : ι → M) :
    (∏ j ∈ univ.erase i, f j) = (∏ j ∈ Ioi i, f j) * ∏ j ∈ Iio i, f j := by
  rw [← compl_singleton, ← Ioi_disjUnion_Iio, prod_disjUnion]

/-- Expanding `(∑ᵢ rᵢ) (∑ᵢ rᵢ²)` into its diagonal `∑ᵢ rᵢ³` and the strictly increasing pairs,
each pair `i < j` contributing `(rᵢ + rⱼ) rᵢ rⱼ`. -/
theorem sum_mul_sum_sq_eq_sum_pow_three_add_sum_sum_Ioi {ι R : Type*} [Fintype ι]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] [LocallyFiniteOrderTop ι] [CommSemiring R]
    (r : ι → R) :
    (∑ i, r i) * ∑ i, r i ^ 2 = ∑ i, r i ^ 3 + ∑ i, ∑ j ∈ Ioi i, (r i + r j) * r i * r j := by
  have hsplit (i : ι) : ∑ j, r i * r j ^ 2 =
      r i ^ 3 + ((∑ j ∈ Ioi i, r i * r j ^ 2) + ∑ j ∈ Iio i, r i * r j ^ 2) := by
    rw [← add_sum_erase _ _ (mem_univ i), sum_erase_univ_eq_sum_Ioi_add_sum_Iio]
    ring
  rw [sum_mul_sum]
  simp_rw [hsplit, sum_add_distrib]
  rw [sum_sum_Iio_eq_sum_sum_Ioi fun i j ↦ r i * r j ^ 2, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun i _ ↦ by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring)

/-- Pairing a weight `w` against the antisymmetric difference `(∑_{j > i} g i j) - ∑_{j < i} g j i`
folds onto strictly increasing index pairs as `∑_{i < j} (w i - w j) * g i j`. -/
theorem sum_mul_sum_Ioi_sub_sum_Iio {ι R : Type*} [Fintype ι] [Preorder ι]
    [LocallyFiniteOrderBot ι] [LocallyFiniteOrderTop ι] [NonUnitalNonAssocRing R]
    (w : ι → R) (g : ι → ι → R) :
    (∑ i, w i * ((∑ j ∈ Ioi i, g i j) - ∑ j ∈ Iio i, g j i)) =
      ∑ i, ∑ j ∈ Ioi i, (w i - w j) * g i j := by
  simp_rw [mul_sub, mul_sum, sum_sub_distrib,
    sum_sum_Iio_eq_sum_sum_Ioi (fun i j ↦ w i * g j i), ← sum_sub_distrib, sub_mul]

end Finset

namespace TauCeti

open Finset

/-- Strictly increasing pairs of indices in `Fin n`. -/
abbrev FinStrictUpper (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Group a product over increasing pairs by the first coordinate. -/
@[to_additive /-- Group a sum over increasing pairs by the first coordinate. -/]
theorem prod_increasingPairs_eq_prod_prod_Ioi {ι M : Type*} [Preorder ι] [DecidableLT ι]
    [Fintype ι] [LocallyFiniteOrderTop ι] [CommMonoid M] (g : ι → ι → M) :
    ∏ p : {p : ι × ι // p.1 < p.2}, g p.val.1 p.val.2 = ∏ i, ∏ j ∈ Ioi i, g i j := by
  rw [← prod_subtype {p : ι × ι | p.1 < p.2} (by simp) (fun p ↦ g p.1 p.2),
    prod_finset_product _ univ Ioi (by simp)]

/-- In a product over strictly increasing pairs, a factor depending only on the first
index occurs once for each larger index. -/
@[to_additive /-- In a sum over strictly increasing pairs, a term depending only on the first
index occurs once for each larger index. -/]
theorem prod_finStrictUpper_fst {M : Type*} [CommMonoid M] {n : ℕ} (g : Fin n → M) :
    ∏ p : FinStrictUpper n, g p.val.1 = ∏ i : Fin n, g i ^ (n - 1 - (i : ℕ)) := by
  rw [prod_increasingPairs_eq_prod_prod_Ioi (fun i _ ↦ g i)]
  simp only [prod_const, Fin.card_Ioi]

/-- A sum over the strictly increasing pairs `i < j` of `Fin n` is the iterated sum over `i < n`
and `i < j < n`. -/
theorem sum_finStrictUpper_eq_sum_range_sum_Ico {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → M) :
    ∑ p : FinStrictUpper n, f p.val.1 p.val.2 = ∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, f i j := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun x : Fin n × Fin n ↦ x.1 < x.2)
      (by simp) (fun x : Fin n × Fin n ↦ f x.1 x.2),
    Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin n, if i < (j : ℕ) then f i j else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if i < j then f i j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- The strictly upper positions in size `n + 1` consist of the first row off the diagonal
and the strictly upper positions in the trailing block. -/
noncomputable def finStrictUpperSuccEquiv (n : ℕ) :
    Fin n ⊕ FinStrictUpper n ≃ FinStrictUpper (n + 1) :=
  Equiv.ofBijective
    (Sum.elim (fun j ↦ ⟨(0, j.succ), Fin.succ_pos j⟩)
      (fun p ↦ ⟨(p.val.1.succ, p.val.2.succ), Fin.succ_lt_succ_iff.mpr p.prop⟩))
    (by
      constructor
      · intro x y h
        have h₁ := congrArg (fun p : FinStrictUpper (n + 1) ↦ p.val.1) h
        have h₂ := congrArg (fun p : FinStrictUpper (n + 1) ↦ p.val.2) h
        cases x <;> cases y
        · exact congrArg Sum.inl (Fin.succ_inj.mp h₂)
        · exact ((Fin.succ_pos _).ne' h₁.symm).elim
        · exact ((Fin.succ_pos _).ne' h₁).elim
        · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.succ_inj.mp h₁) (Fin.succ_inj.mp h₂)))
      · rintro ⟨⟨i, j⟩, h⟩
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact (lt_irrefl _ h).elim
          | succ j => exact ⟨Sum.inl j, rfl⟩
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ h).elim
          | succ j => exact ⟨Sum.inr ⟨(i, j), Fin.succ_lt_succ_iff.mp h⟩, rfl⟩)

@[simp]
theorem finStrictUpperSuccEquiv_inl {n : ℕ} (j : Fin n) :
    finStrictUpperSuccEquiv n (.inl j) = ⟨(0, j.succ), Fin.succ_pos j⟩ :=
  (rfl)

@[simp]
theorem finStrictUpperSuccEquiv_inr {n : ℕ} (p : FinStrictUpper n) :
    finStrictUpperSuccEquiv n (.inr p) =
      ⟨(p.val.1.succ, p.val.2.succ), Fin.succ_lt_succ_iff.mpr p.prop⟩ :=
  (rfl)

/-- A sum over bounded pairs of indices of total degree less than the bound equals the
antidiagonal sum, provided the summands agree under the natural-index coercions. -/
theorem sum_fin_product_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M] {n d : ℕ}
    (hd : d < n) (f : Fin n × Fin n → M) (g : ℕ × ℕ → M)
    (hfg : ∀ l, (l.1 : ℕ) + (l.2 : ℕ) = d → f l = g (l.1, l.2)) :
    (∑ l : Fin n × Fin n with (l.1 : ℕ) + (l.2 : ℕ) = d, f l) =
      ∑ l ∈ antidiagonal d, g l := by
  refine sum_bij' (fun l _ ↦ ((l.1 : ℕ), (l.2 : ℕ)))
    (fun l hl ↦ (⟨l.1, by grind [mem_antidiagonal]⟩, ⟨l.2, by grind [mem_antidiagonal]⟩))
    (by simp) (by simp +contextual) (by simp) (by simp) fun l hl ↦ hfg l (mem_filter.mp hl).2

/-- Peel the first two indices off a product over the increasing pairs of `Fin (m + 2)`. -/
theorem prod_prod_Ioi_eq_of_two {M : Type*} [CommMonoid M] {m : ℕ}
    (f : Fin (m + 2) → Fin (m + 2) → M) :
    ∏ i, ∏ j ∈ Ioi i, f i j =
      f 0 1 * ((∏ k : Fin m, f 0 k.succ.succ) * ∏ k : Fin m, f 1 k.succ.succ) *
        ∏ i : Fin m, ∏ j ∈ Ioi i, f i.succ.succ j.succ.succ := by
  simp only [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, Fin.succ_zero_eq_one]
  ac_rfl

/-- The product over the three increasing pairs of `Fin 3`. -/
theorem prod_prod_Ioi_three {M : Type*} [CommMonoid M] (f : Fin 3 → Fin 3 → M) :
    ∏ i, ∏ j ∈ Ioi i, f i j = f 0 1 * f 0 2 * f 1 2 := by
  simp [Fin.prod_univ_succ, Fin.prod_Ioi_succ, mul_assoc]

/-- The product over the six increasing pairs of `Fin 4`. -/
theorem prod_prod_Ioi_four {M : Type*} [CommMonoid M] (f : Fin 4 → Fin 4 → M) :
    ∏ i, ∏ j ∈ Ioi i, f i j = f 0 1 * f 0 2 * f 0 3 * f 1 2 * f 1 3 * f 2 3 := by
  simp [Fin.prod_univ_succ, Fin.prod_Ioi_succ, mul_assoc]

/-- Reversing the finite order interchanges the arguments of a product over increasing pairs. -/
@[to_additive /-- Reversing the finite order interchanges the arguments of a sum over
increasing pairs. -/]
theorem prod_prod_Ioi_rev {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    (∏ i, ∏ j ∈ Ioi i, f i j) = ∏ i : Fin n, ∏ j ∈ Ioi i, f (Fin.rev j) i.rev := by
  rw [← Finset.prod_prod_Iio_eq_prod_prod_Ioi (fun i j : Fin n ↦ f i.rev j.rev)]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  refine Finset.prod_nbij' Fin.rev Fin.rev
    (fun j hj ↦ mem_Iio.2 (Fin.rev_lt_rev.2 (mem_Ioi.1 hj)))
    (fun j hj ↦ mem_Ioi.2 (by simpa using Fin.rev_lt_rev.2 (mem_Iio.1 hj)))
    (fun _ _ ↦ Fin.rev_rev _) (fun _ _ ↦ Fin.rev_rev _) fun j _ ↦ ?_
  rw [Fin.rev_rev]

/-- A pair product on a tuple extended by a final entry splits into the old pairs and the
pairings with that entry. -/
@[to_additive /-- A pair sum on a tuple extended by a final entry splits into the old pairs and
the pairings with that entry. -/]
theorem prod_prod_Ioi_snoc {A M : Type*} [CommMonoid M] {n : ℕ}
    (f : A → A → M) (w : Fin n → A) (a : A) :
    (∏ i : Fin (n + 1), ∏ j ∈ (Ioi i : Finset (Fin (n + 1))),
      f (Fin.snoc (α := fun _ => A) w a i) (Fin.snoc (α := fun _ => A) w a j)) =
      (∏ i : Fin n, ∏ j ∈ Ioi i, f (w i) (w j)) *
        (∏ i : Fin n, f (w i) a) := by
  have hIoi (i : Fin n) :
      (Ioi i.castSucc : Finset (Fin (n + 1))) =
        insert (Fin.last n) ((Ioi i).map Fin.castSuccEmb) := by
    ext j
    rcases j.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
    · simp [Fin.le_last]
    · simp
  have hlast (i : Fin n) : Fin.last n ∉ (Ioi i).map Fin.castSuccEmb := by simp
  rw [Fin.prod_univ_castSucc]
  simp_rw [hIoi, prod_insert (hlast _), prod_map]
  simp [Fin.top_eq_last, prod_mul_distrib, mul_comm]

/-- The pair product of concatenated tuples is the product over pairs in each tuple and over
all pairs with one entry in each tuple. -/
theorem prod_prod_Ioi_append {A M : Type*} [CommMonoid M] {n m : ℕ}
    (f : A → A → M) (w : Fin n → A) (v : Fin m → A) :
    (∏ i : Fin (n + m), ∏ j ∈ Ioi i, f (Fin.append w v i) (Fin.append w v j)) =
      (∏ i : Fin n, ∏ j ∈ Ioi i, f (w i) (w j)) *
      (∏ i : Fin m, ∏ j ∈ Ioi i, f (v i) (v j)) *
      (∏ i : Fin n, ∏ j : Fin m, f (w i) (v j)) := by
  induction m with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst v
    simp
  | succ m ih =>
    let v₀ := Fin.init v
    let b := v (Fin.last m)
    have hv : v = Fin.snoc v₀ b := (Fin.snoc_init_self v).symm
    rw [hv, Fin.append_snoc]
    -- `Nat.add_succ` makes `n + (m + 1)` and `(n + m) + 1` definitionally equal here.
    -- The remaining `change` exposes the `Fin.snoc` expression used by the snoc lemma.
    change (∏ i : Fin ((n + m) + 1), ∏ j ∈ Ioi i,
      f (Fin.snoc (α := fun _ => A) (Fin.append w v₀) b i)
        (Fin.snoc (α := fun _ => A) (Fin.append w v₀) b j)) = _
    rw [prod_prod_Ioi_snoc f (Fin.append w v₀) b]
    rw [prod_prod_Ioi_snoc f v₀ b, ih v₀]
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hcross : (∏ i : Fin (n + m), f (Fin.append w v₀ i) b) =
        (∏ i : Fin n, f (w i) b) * ∏ i : Fin m, f (v₀ i) b := by
      rw [Fin.prod_univ_add]
      simp
    rw [hcross]
    simp only [Finset.prod_mul_distrib]
    ac_rfl

/-- The pairwise product of a concatenation for a bimultiplicative pairing. -/
theorem prod_prod_Ioi_append_of_mul {A M : Type*} [CommMonoid A] [CommMonoid M] (F : A → A → M)
    (hone_left : ∀ b, F 1 b = 1) (hone_right : ∀ a, F a 1 = 1)
    (hmul_left : ∀ a b c, F (a * b) c = F a c * F b c)
    (hmul_right : ∀ a b c, F a (b * c) = F a b * F a c)
    {m n : ℕ} (p : Fin m → A) (q : Fin n → A) :
    (∏ i, ∏ j ∈ Ioi i, F (Fin.append p q i) (Fin.append p q j)) =
      (∏ i, ∏ j ∈ Ioi i, F (p i) (p j)) *
        (∏ i, ∏ j ∈ Ioi i, F (q i) (q j)) *
        F (∏ i, p i) (∏ j, q j) := by
  let h₁ (a : A) : A →* M := {
    toFun := F a
    map_one' := hone_right a
    map_mul' := hmul_right a }
  let h₂ (b : A) : A →* M := {
    toFun := fun a => F a b
    map_one' := hone_left b
    map_mul' := fun a c => hmul_left a c b }
  rw [prod_prod_Ioi_append]
  congr 1
  calc
    (∏ i, ∏ j, F (p i) (q j)) = ∏ i, F (p i) (∏ j, q j) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (map_prod (h₁ (p i)) q Finset.univ).symm
    _ = F (∏ i, p i) (∏ j, q j) :=
      (map_prod (h₂ (∏ j, q j)) p Finset.univ).symm

/-- The pairwise sum of a concatenation for a pairing that turns products in either argument into
sums. -/
theorem sum_sum_Ioi_append_of_mul {A M : Type*} [CommMonoid A] [AddCommMonoid M] (F : A → A → M)
    (hone_left : ∀ b, F 1 b = 0) (hone_right : ∀ a, F a 1 = 0)
    (hmul_left : ∀ a b c, F (a * b) c = F a c + F b c)
    (hmul_right : ∀ a b c, F a (b * c) = F a b + F a c)
    {m n : ℕ} (p : Fin m → A) (q : Fin n → A) :
    (∑ i, ∑ j ∈ Ioi i, F (Fin.append p q i) (Fin.append p q j)) =
      (∑ i, ∑ j ∈ Ioi i, F (p i) (p j)) +
        (∑ i, ∑ j ∈ Ioi i, F (q i) (q j)) +
        F (∏ i, p i) (∏ j, q j) := by
  apply Multiplicative.ofAdd.injective
  simpa only [ofAdd_add, ofAdd_sum] using prod_prod_Ioi_append_of_mul
    (fun a b => Multiplicative.ofAdd (F a b))
    (fun b => by rw [hone_left, ofAdd_zero]) (fun a => by rw [hone_right, ofAdd_zero])
    (fun a b c => by rw [hmul_left, ofAdd_add]) (fun a b c => by rw [hmul_right, ofAdd_add]) p q

/-- Scaling every coefficient in a pairwise product for a symmetric bimultiplicative
pairing. The self-pairing law supplies the correction for each coefficient pair. -/
theorem prod_prod_Ioi_scale {A M : Type*} [CommMonoid A] [CommMonoid M] (F : A → A → M)
    {s : A}
    (hmul_right : ∀ a b c, F a (b * c) = F a b * F a c)
    (hcomm : ∀ a b, F a b = F b a) (a : A) (hself : F a a = F a s)
    {n : ℕ} (w : Fin n → A) :
    (∏ i, ∏ j ∈ Ioi i, F (a * w i) (a * w j)) =
      (∏ i, ∏ j ∈ Ioi i, F (w i) (w j)) *
        F a s ^ n.choose 2 * F a (∏ i, w i) ^ (n - 1) := by
  have hmul_left (x y z : A) : F (x * y) z = F x z * F y z := by
    rw [hcomm (x * y) z, hmul_right, hcomm z x, hcomm z y]
  have hmulmul (b c : A) :
      F (a * b) (a * c) = F b c * F a s * F a b * F a c := by
    rw [hmul_left, hmul_right, hmul_right, hself, hcomm b a]
    ac_rfl
  have hprod_nonempty {k : ℕ} (v : Fin (k + 1) → A) :
      (∏ i, F a (v i)) = F a (∏ i, v i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (∏ i, F a (v i)) = F a (v 0) * ∏ i : Fin (k + 1), F a (v i.succ) :=
          Fin.prod_univ_succ _
        _ = F a (v 0) * F a (∏ i : Fin (k + 1), v i.succ) :=
          congrArg (F a (v 0) * ·) (ih (fun i => v i.succ))
        _ = F a (∏ i, v i) := by rw [Fin.prod_univ_succ v, hmul_right]
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      let w₀ := Fin.init w
      let b := w (Fin.last (n + 1))
      have hw : w = Fin.snoc w₀ b := (Fin.snoc_init_self w).symm
      rw [hw]
      have hs (i : Fin ((n + 1) + 1)) :
          a * Fin.snoc (α := fun _ => A) w₀ b i =
            Fin.snoc (α := fun _ => A) (fun j => a * w₀ j) (a * b) i := by
        rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl <;> simp
      simp_rw [hs]
      have hchoose : ((n + 1) + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      rw [prod_prod_Ioi_snoc F (fun j => a * w₀ j) (a * b),
        prod_prod_Ioi_snoc F w₀ b, ih w₀, Fin.prod_snoc, Nat.add_sub_cancel]
      simp_rw [hmulmul]
      simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hprod_nonempty w₀,
        hmul_right, mul_pow, hchoose, pow_add, Nat.add_sub_cancel, pow_succ]
      ac_rfl

/-- Multiply over the off-diagonal pairs by grouping each increasing pair with its transpose. -/
@[to_additive
  /-- In a linear order, sum over the off-diagonal pairs of a finite set by adding each increasing
pair to its transpose. -/]
theorem _root_.Finset.prod_offDiag_eq_prod_lt_mul_swap {ι M : Type*} [LinearOrder ι] [CommMonoid M]
    (s : Finset ι) (f : ι × ι → M) :
    (∏ p ∈ s.offDiag, f p) = ∏ p ∈ s ×ˢ s with p.1 < p.2, (f p * f p.swap) := by
  have hsplit : s.offDiag = {p ∈ s ×ˢ s | p.1 < p.2} ∪ {p ∈ s ×ˢ s | p.2 < p.1} := by
    ext p
    simp only [mem_offDiag, mem_union, mem_filter, mem_product, ← and_or_left, ne_iff_lt_or_gt]
    tauto
  have hdisj : Disjoint {p ∈ s ×ˢ s | p.1 < p.2} {p ∈ s ×ˢ s | p.2 < p.1} :=
    disjoint_filter.mpr fun _ _ h h' ↦ h.not_gt h'
  rw [hsplit, prod_union hdisj, prod_mul_distrib]
  congr 1
  exact prod_nbij' Prod.swap Prod.swap (by simp +contextual) (by simp +contextual) (by simp)
    (by simp) (by simp)

/-- Split the product over a finite square into the diagonal and paired transposes. -/
@[to_additive
  /-- **A sum over the ordered pairs of a finite set, split into the diagonal and the increasing
pairs.** A function sums over `s ×ˢ s` to its sum over the diagonal, plus the sum over the
increasing pairs of its value together with its value at the transposed pair. -/]
theorem _root_.Finset.prod_product_self_eq_prod_diag_mul_prod_lt_mul_swap {l M : Type*}
    [LinearOrder l] [CommMonoid M] (s : Finset l) (F : l × l → M) :
    ∏ ij ∈ s ×ˢ s, F ij =
      (∏ a ∈ s, F (a, a)) * ∏ ij ∈ s ×ˢ s with ij.1 < ij.2, (F ij * F ij.swap) := by
  conv_lhs => rw [← diag_union_offDiag, prod_union (disjoint_diag_offDiag _), prod_diag,
    prod_offDiag_eq_prod_lt_mul_swap]

/-- Split the product over all ordered pairs into the diagonal and paired transposes. -/
@[to_additive sum_univ_prod_eq_sum_diag_add_sum_lt_add_swap
  /-- **A sum over all ordered pairs, split into the diagonal and the increasing pairs.** A function
sums over `l × l` to its sum over the diagonal, plus the sum over the increasing pairs of its value
together with its value at the transposed pair. -/]
theorem prod_univ_prod_eq_prod_diag_mul_prod_lt_mul_swap {l : Type*} [Fintype l] [LinearOrder l]
    {M : Type*} [CommMonoid M] (F : l × l → M) :
    ∏ ij : l × l, F ij =
      (∏ a, F (a, a)) * ∏ ij ∈ {ij : l × l | ij.1 < ij.2}, (F ij * F ij.swap) := by
  rw [← univ_product_univ, prod_product_self_eq_prod_diag_mul_prod_lt_mul_swap]

/-- A sum over the words `w : Fin 2 → l` of length two is its sum over the constant words, plus the
sum over the increasing pairs of letters of the term and its transpose. -/
theorem sum_finTwoArrow_eq_sum_diag_add_sum_lt_add_swap {l : Type*} [Fintype l] [LinearOrder l]
    {M : Type*} [AddCommMonoid M] (f : l → l → M) :
    ∑ w : Fin 2 → l, f (w 0) (w 1) =
      ∑ a, f a a + ∑ ij ∈ {ij : l × l | ij.1 < ij.2}, (f ij.1 ij.2 + f ij.2 ij.1) := by
  rw [Fintype.sum_finTwoArrow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Fintype.sum_prod_type', sum_univ_prod_eq_sum_diag_add_sum_lt_add_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]

/-- **A sum over all ordered pairs, folded onto the increasing ones.** A function vanishing on the
diagonal sums over `l × l` to the sum over the increasing pairs of its value together with its
value at the transposed pair. -/
theorem sum_univ_prod_eq_sum_lt_add_swap {l : Type*} [Fintype l] [LinearOrder l] {M : Type*}
    [AddCommMonoid M] (F : l × l → M) (hdiag : ∀ a, F (a, a) = 0) :
    ∑ ij : l × l, F ij =
      ∑ ij ∈ {ij : l × l | ij.1 < ij.2}, (F ij + F ij.swap) := by
  rw [sum_univ_prod_eq_sum_diag_add_sum_lt_add_swap, Finset.sum_eq_zero fun a _ ↦ hdiag a,
    zero_add]

/-- A symmetric double product is its diagonal times the square of the product over
increasing pairs. -/
@[to_additive
  /-- A symmetric double sum is its diagonal plus twice the sum over increasing pairs. -/]
theorem prod_symmetric_pairs {α G : Type*} [Fintype α] [LinearOrder α] [CommMonoid G]
    (g : α → α → G) (hs : ∀ i j, g i j = g j i) :
    (∏ i, ∏ j, g i j) =
      (∏ i, g i i) * (∏ p : {p : α × α // p.1 < p.2}, g p.val.1 p.val.2) ^ 2 := by
  rw [← Fintype.prod_prod_type', prod_univ_prod_eq_prod_diag_mul_prod_lt_mul_swap, ← prod_pow,
    ← prod_subtype {p : α × α | p.1 < p.2} (by simp) fun p ↦ g p.1 p.2 ^ 2]
  simp only [Prod.fst_swap, Prod.snd_swap, hs _ (Prod.fst _), pow_two]

/-- A symmetric product over increasing pairs is invariant under arbitrary reindexing. -/
@[to_additive /-- A symmetric sum over increasing pairs is invariant under arbitrary reindexing. -/]
theorem prod_increasingPairs_comp_equiv {ι κ M : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] [CommMonoid M] (f : κ → κ → M) (e : ι ≃ κ)
    (hf : ∀ i j, f i j = f j i) :
    ∏ p : {p : ι × ι // p.1 < p.2}, f (e p.val.1) (e p.val.2) =
      ∏ p : {p : κ × κ // p.1 < p.2}, f p.val.1 p.val.2 := by
  refine Fintype.prod_equiv e.increasingPairCongr _ _ ?_
  rintro ⟨⟨i, j⟩, _⟩
  rcases le_total (e i) (e j) with h | h <;> simp [h, hf]

/-- **A product over the increasing pairs of a symmetric function is permutation invariant:**
for symmetric `f`, `∏_{i<j} f (σ i) (σ j) = ∏_{i<j} f i j` for every permutation `σ`. -/
@[to_additive /-- **A sum over the increasing pairs of a symmetric function is permutation
invariant:** for symmetric `f`, `∑_{i<j} f (σ i) (σ j) = ∑_{i<j} f i j` for every permutation
`σ`. -/]
theorem prod_prod_Ioi_comp_perm {ι M : Type*} [LinearOrder ι] [Fintype ι]
    [LocallyFiniteOrderTop ι] [CommMonoid M] (f : ι → ι → M) (σ : Equiv.Perm ι)
    (hf : ∀ i j, f i j = f j i) :
    ∏ i, ∏ j ∈ Ioi i, f (σ i) (σ j) = ∏ i, ∏ j ∈ Ioi i, f i j := by
  rw [← prod_increasingPairs_eq_prod_prod_Ioi (fun i j ↦ f (σ i) (σ j)),
    ← prod_increasingPairs_eq_prod_prod_Ioi f]
  exact prod_increasingPairs_comp_equiv f σ hf

/-- **An off-diagonal pairing against an antisymmetric kernel, folded onto increasing pairs.**
Summing `u i * ∑ j ∈ univ.erase i, k i j` folds onto strictly increasing pairs `i < j` as
`∑ i, ∑ j ∈ Ioi i, (u i - u j) * k i j`. Only off-diagonal antisymmetry (`i < j → k j i = -k i j`)
is required, since the diagonal is excluded from `univ.erase i`. -/
theorem sum_mul_sum_erase_eq_sum_sum_Ioi {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] [NonUnitalNonAssocRing R]
    (u : ι → R) (k : ι → ι → R) (hk : ∀ ⦃i j : ι⦄, i < j → k j i = -k i j) :
    ∑ i, u i * ∑ j ∈ univ.erase i, k i j = ∑ i, ∑ j ∈ Ioi i, (u i - u j) * k i j := by
  let : LocallyFiniteOrderBot ι :=
    { finsetIio := fun a ↦ univ.filter (· < a)
      finsetIic := fun a ↦ univ.filter (· ≤ a)
      finset_mem_Iic := fun _ _ ↦ by simp
      finset_mem_Iio := fun _ _ ↦ by simp }
  have hpull : ∑ i, u i * ∑ j ∈ univ.erase i, k i j = ∑ i, ∑ j ∈ {i}ᶜ, u i * k i j :=
    sum_congr rfl fun i _ ↦ by rw [compl_singleton, mul_sum]
  rw [hpull, ← sum_sum_Ioi_add_eq_sum_sum_off_diag (fun j i ↦ u i * k i j)]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
  rw [hk (mem_Ioi.1 hj), mul_neg, ← sub_eq_add_neg, ← sub_mul]

section StrictUpper

/-- The strictly upper-triangular positions `(i, j)`, `i < j`, of a matrix indexed by `ℕ`. -/
abbrev StrictUpper := {ij : ℕ × ℕ // ij.1 < ij.2}

/-- A strictly increasing pair of indices in `Fin n`, as a strictly upper position of the matrix
indexed by `ℕ`. -/
def FinStrictUpper.toStrictUpper {n : ℕ} (u : FinStrictUpper n) : StrictUpper :=
  ⟨(u.val.1.val, u.val.2.val), by exact_mod_cast u.property⟩

/-- The row and column labels of a finite strictly upper position in the infinite array. -/
@[simp]
theorem FinStrictUpper.val_toStrictUpper {n : ℕ} (u : FinStrictUpper n) :
    u.toStrictUpper.val = (u.val.1.val, u.val.2.val) :=
  (rfl)

/-- The finite strictly upper position with row `i` and column `j` is the position `(i, j)` of the
infinite array. -/
@[simp]
theorem FinStrictUpper.toStrictUpper_mk {n : ℕ} (i j : Fin n) (h : i < j) :
    FinStrictUpper.toStrictUpper ⟨(i, j), h⟩ = ⟨(i.val, j.val), Fin.lt_def.1 h⟩ :=
  (rfl)

/-- The column label of a finite strictly upper position of `Fin n` is below `n`. -/
theorem FinStrictUpper.toStrictUpper_val_snd_lt {n : ℕ} (u : FinStrictUpper n) :
    u.toStrictUpper.val.2 < n := by
  rw [FinStrictUpper.val_toStrictUpper]
  exact u.val.2.isLt

/-- The strictly upper positions of `Fin n` are the strictly upper positions of the infinite array
whose column label is below `n`. -/
def finStrictUpperEquivSubtype (n : ℕ) :
    FinStrictUpper n ≃ {ij : StrictUpper // ij.val.2 < n} where
  toFun u := ⟨u.toStrictUpper, u.toStrictUpper_val_snd_lt⟩
  invFun ij := ⟨(⟨ij.val.val.1, ij.val.property.trans ij.property⟩, ⟨ij.val.val.2, ij.property⟩),
    Fin.mk_lt_mk.2 ij.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forgetting the column bound of a finite strictly upper position gives its position in the
infinite array. -/
@[simp]
theorem coe_finStrictUpperEquivSubtype_apply {n : ℕ} (u : FinStrictUpper n) :
    (finStrictUpperEquivSubtype n u : StrictUpper) = u.toStrictUpper :=
  (rfl)

/-- The finite position of a strictly upper position with column below `n` has the same position
in the infinite array. -/
@[simp]
theorem FinStrictUpper.toStrictUpper_finStrictUpperEquivSubtype_symm_apply {n : ℕ}
    (ij : {ij : StrictUpper // ij.val.2 < n}) :
    ((finStrictUpperEquivSubtype n).symm ij).toStrictUpper = ij.val :=
  (rfl)

/-- Distinct strictly upper positions of `Fin n` are distinct positions of the infinite array. -/
theorem FinStrictUpper.toStrictUpper_injective {n : ℕ} :
    Function.Injective (FinStrictUpper.toStrictUpper (n := n)) := fun _ _ h ↦
  (finStrictUpperEquivSubtype n).injective (Subtype.ext h)

/-- The column-order index `j.choose 2 + i` of a strictly upper position `(i, j)` is below
`n.choose 2` exactly when its column `j` is below `n`. This is the simp normal form of corner
membership for the enumeration `strictUpperEquivNat`, after `strictUpperEquivNat_apply`. -/
@[simp]
theorem choose_two_add_lt_choose_two_iff (ij : StrictUpper) (n : ℕ) :
    ij.val.2.choose 2 + ij.val.1 < n.choose 2 ↔ ij.val.2 < n := by
  constructor
  · contrapose!
    intro h
    exact (Nat.choose_mono 2 h).trans (Nat.le_add_right _ _)
  · intro h
    calc
      _ < (ij.val.2 + 1).choose 2 := by
        rw [Nat.choose_succ_succ' _ 1, Nat.choose_one_right, Nat.add_comm ij.val.2]
        exact Nat.add_lt_add_left ij.prop _
      _ ≤ _ := Nat.choose_mono 2 h

/-- The column-by-column enumeration of strictly upper-triangular positions. -/
noncomputable def strictUpperEquivNat : StrictUpper ≃ ℕ := by
  refine Equiv.ofBijective (fun ij ↦ ij.val.2.choose 2 + ij.val.1) ⟨?_, ?_⟩
  · intro x y h
    dsimp only at h
    have hx := (choose_two_add_lt_choose_two_iff x (y.val.2 + 1)).mp (h.symm ▸
      (choose_two_add_lt_choose_two_iff y (y.val.2 + 1)).mpr (Nat.lt_succ_self _))
    have hy := (choose_two_add_lt_choose_two_iff y (x.val.2 + 1)).mp (h ▸
      (choose_two_add_lt_choose_two_iff x (x.val.2 + 1)).mpr (Nat.lt_succ_self _))
    have hs : x.val.2 = y.val.2 := by omega
    exact Subtype.ext (Prod.ext (by rw [hs, Nat.add_right_inj] at h; exact h) hs)
  · intro k
    induction k with
    | zero => exact ⟨⟨(0, 1), by decide⟩, by simp⟩
    | succ k ih =>
      obtain ⟨⟨⟨i, j⟩, hij⟩, hk⟩ := ih
      dsimp only at hk
      by_cases h : i + 1 < j
      · refine ⟨⟨(i + 1, j), h⟩, ?_⟩
        dsimp only
        omega
      · refine ⟨⟨(0, j + 1), Nat.zero_lt_succ _⟩, ?_⟩
        dsimp only
        rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
        simp only [Nat.reduceAdd]
        omega

/-- The index of a strictly upper position is the size of the preceding columns plus its row. -/
@[simp]
theorem strictUpperEquivNat_apply (ij : StrictUpper) :
    strictUpperEquivNat ij = ij.val.2.choose 2 + ij.val.1 :=
  (rfl)

/-- The column enumeration starts at the position `(0, 1)`. -/
@[simp]
theorem strictUpperEquivNat_symm_zero : strictUpperEquivNat.symm 0 = ⟨(0, 1), by decide⟩ :=
  strictUpperEquivNat.symm_apply_eq.2 (by simp)

/-- The position with index `k` in the column enumeration has column below `n` exactly when `k` is
below `n.choose 2`. -/
@[simp]
theorem strictUpperEquivNat_symm_apply_val_snd_lt_iff (k n : ℕ) :
    (strictUpperEquivNat.symm k).val.2 < n ↔ k < n.choose 2 := by
  rw [← choose_two_add_lt_choose_two_iff, ← strictUpperEquivNat_apply, Equiv.apply_symm_apply]

/-- The column-order enumeration restricted to the strictly upper positions of `Fin n`. -/
noncomputable def finStrictUpperEquiv (n : ℕ) : FinStrictUpper n ≃ Fin (n.choose 2) :=
  ((finStrictUpperEquivSubtype n).trans (strictUpperEquivNat.subtypeEquiv fun ij ↦ by
    simp only [strictUpperEquivNat_apply, choose_two_add_lt_choose_two_iff])).trans
      Fin.equivSubtype.symm

/-- There are `n.choose 2` strictly increasing pairs in `Fin n`. -/
@[simp]
theorem card_finStrictUpper (n : ℕ) : Fintype.card (FinStrictUpper n) = n.choose 2 :=
  (Fintype.card_congr (finStrictUpperEquiv n)).trans (Fintype.card_fin _)

/-- There are `n (n + 1) / 2` pairs `(a, b)` in `Fin n` with `a ≤ b`: the `n` diagonal pairs and
the strictly increasing pairs. -/
theorem two_mul_card_fin_sum_finStrictUpper (n : ℕ) :
    2 * Fintype.card (Fin n ⊕ FinStrictUpper n) = n * (n + 1) := by
  have h : Fintype.card (Fin n ⊕ FinStrictUpper n) = (n + 1).choose 2 := by
    rw [Fintype.card_sum, card_finStrictUpper, Fintype.card_fin, Nat.choose_succ_succ,
      Nat.choose_one_right]
  rw [h, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1),
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

/-- The finite enumeration gives the same index as the infinite column enumeration. -/
@[simp]
theorem finStrictUpperEquiv_apply_val (n : ℕ) (ij : FinStrictUpper n) :
    (finStrictUpperEquiv n ij).val = strictUpperEquivNat ij.toStrictUpper := by
  simp only [finStrictUpperEquiv, Equiv.trans_apply, Fin.equivSubtype_symm_apply,
    Equiv.subtypeEquiv_apply, coe_finStrictUpperEquivSubtype_apply]

/-- An index of the finite enumeration corresponds to the same strictly upper position as in the
infinite column enumeration. -/
@[simp]
theorem FinStrictUpper.toStrictUpper_finStrictUpperEquiv_symm_apply (n : ℕ)
    (k : Fin (n.choose 2)) :
    ((finStrictUpperEquiv n).symm k).toStrictUpper = strictUpperEquivNat.symm k := by
  apply strictUpperEquivNat.injective
  rw [← finStrictUpperEquiv_apply_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A sum over the strictly upper positions of `Fin n` is the sum over the corresponding prefix of
the column-order enumeration. -/
theorem sum_finStrictUpper_eq_sum_range {E : Type*} [AddCommMonoid E]
    (n : ℕ) (f : StrictUpper → E) :
    ∑ ij : FinStrictUpper n, f ij.toStrictUpper =
      ∑ k ∈ range (n.choose 2), f (strictUpperEquivNat.symm k) := by
  calc
    _ = ∑ k : Fin (n.choose 2), f (strictUpperEquivNat.symm k) :=
      Fintype.sum_equiv (finStrictUpperEquiv n) _ _ fun ij ↦ by
        rw [finStrictUpperEquiv_apply_val, Equiv.symm_apply_apply]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k ↦ f (strictUpperEquivNat.symm k)) (n.choose 2)

end StrictUpper

end TauCeti

namespace Finset

/-- For an exchange of adjacent elements `a ⋖ b` of `s`, the products over the increasing pairs of
`s` before and after the exchange share a common product, with only the factor at the exchanged pair
differing. No cancellation or nonvanishing assumption is needed. -/
@[to_additive /-- For an exchange of adjacent elements `a ⋖ b` of `s`, the sums over the increasing
pairs of `s` before and after the exchange share a common sum, with only the term at the exchanged
pair differing. No cancellation assumption is needed. -/]
theorem exists_prod_lt_comp_swap {α M : Type*} [LinearOrder α] [CommMonoid M]
    (F : α → α → M) {s : Finset α} {a b : α} (hab : a ⋖ b) (ha : a ∈ s) (hb : b ∈ s) : ∃ R : M,
      (∏ p ∈ s ×ˢ s, if p.1 < p.2 then F (Equiv.swap a b p.1) (Equiv.swap a b p.2)
        else 1) = F b a * R ∧
      (∏ p ∈ s ×ˢ s, if p.1 < p.2 then F p.1 p.2 else 1) = F a b * R := by
  set σ := Equiv.swap a b
  have hσ {x : α} : σ x ∈ s ↔ x ∈ s := Equiv.swap_apply_mem_iff (iff_of_true ha hb)
  set t := ((s ×ˢ s).erase (a, b)).erase (b, a)
  have hsplit (H : α × α → M) :
      ∏ p ∈ s ×ˢ s, H p = H (a, b) * (H (b, a) * ∏ p ∈ t, H p) := by
    rw [mul_prod_erase _ _ (by simp [hab.lt.ne', ha, hb]),
      mul_prod_erase _ _ (mem_product.2 ⟨ha, hb⟩)]
  have hσprod : (∏ p ∈ s ×ˢ s, if p.1 < p.2 then F (σ p.1) (σ p.2) else 1) =
      ∏ p ∈ s ×ˢ s, if σ p.1 < σ p.2 then F p.1 p.2 else 1 :=
    prod_equiv (σ.prodCongr σ) (fun p ↦ by simp [hσ]) fun p _ ↦ by simp [σ]
  have hcongr : (∏ p ∈ t, if σ p.1 < σ p.2 then F p.1 p.2 else 1) =
      ∏ p ∈ t, if p.1 < p.2 then F p.1 p.2 else 1 := prod_congr rfl fun p hp ↦ by
    simp only [t, mem_erase, ne_eq] at hp
    simp only [σ, Equiv.swap_apply_lt_swap_apply_iff hab
      (fun h ↦ hp.2.1 (Prod.ext h.1 h.2)) (fun h ↦ hp.1 (Prod.ext h.1 h.2))]
  refine ⟨∏ p ∈ t, if p.1 < p.2 then F p.1 p.2 else 1, ?_, ?_⟩
  · rw [hσprod, hsplit, hcongr]
    simp [σ, hab.lt, hab.lt.not_gt]
  · rw [hsplit]
    simp [hab.lt, hab.lt.not_gt]

/-- Swapping adjacent indices in a product over the increasing pairs of `s` exchanges the factor
`f i j` for `f j i`. -/
@[to_additive /-- Swapping adjacent indices in a sum over the increasing pairs of `s` exchanges the
term `f i j` for `f j i`. -/]
theorem prod_lt_comp_swap_mul {α M : Type*} [LinearOrder α] [CommMonoid M]
    (f : α → α → M) {s : Finset α} {i j : α} (hij : i ⋖ j) (hi : i ∈ s) (hj : j ∈ s) :
    (∏ a ∈ s, ∏ b ∈ s, if a < b then f (Equiv.swap i j a) (Equiv.swap i j b) else 1) * f i j =
      (∏ a ∈ s, ∏ b ∈ s, if a < b then f a b else 1) * f j i := by
  obtain ⟨R, h₁, h₂⟩ := exists_prod_lt_comp_swap f hij hi hj
  rw [prod_product] at h₁ h₂
  rw [h₁, h₂]
  ac_rfl

/-- Swapping adjacent indices in a product over the increasing pairs of `s` replaces only their
mutual factor. -/
@[to_additive /-- Swapping adjacent indices in a sum over the increasing pairs of `s` replaces only
their mutual term. -/]
theorem prod_lt_comp_swap {α M : Type*} [LinearOrder α] [CommGroup M]
    (f : α → α → M) {s : Finset α} {i j : α} (hij : i ⋖ j) (hi : i ∈ s) (hj : j ∈ s) :
    (∏ a ∈ s, ∏ b ∈ s, if a < b then f (Equiv.swap i j a) (Equiv.swap i j b) else 1) =
      (∏ a ∈ s, ∏ b ∈ s, if a < b then f a b else 1) * f j i / f i j :=
  eq_div_of_mul_eq' (prod_lt_comp_swap_mul f hij hi hj)

/-- A function symmetric on a finite set `s` in a linear order sums over the ordered pairs of
distinct elements of `s` to twice its sum over the increasing pairs. -/
theorem sum_sum_filter_ne_eq_two_nsmul_sum_sum_filter_lt {ι M : Type*} [LinearOrder ι]
    [AddCommMonoid M] (s : Finset ι) (f : ι → ι → M) (hf : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i) :
    ∑ a₁ ∈ s, ∑ a₂ ∈ s with a₂ ≠ a₁, f a₁ a₂ = 2 • ∑ b ∈ s, ∑ a ∈ s with a < b, f a b := by
  have hoff : s.offDiag = {p ∈ s ×ˢ s | p.2 ≠ p.1} := by
    ext ⟨a, b⟩
    simp only [mem_offDiag, mem_filter, mem_product]
    exact ⟨fun ⟨ha, hb, h⟩ ↦ ⟨⟨ha, hb⟩, h.symm⟩, fun ⟨⟨ha, hb⟩, h⟩ ↦ ⟨ha, hb, h.symm⟩⟩
  calc ∑ a₁ ∈ s, ∑ a₂ ∈ s with a₂ ≠ a₁, f a₁ a₂
      = ∑ p ∈ s.offDiag, f p.1 p.2 := by
        rw [hoff, sum_filter, sum_product]
        simp_rw [sum_filter]
    _ = ∑ p ∈ s ×ˢ s with p.1 < p.2, 2 • f p.1 p.2 := by
        rw [Finset.sum_offDiag_eq_sum_lt_add_swap]
        refine sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hp, -⟩ := mem_filter.1 hp
        rw [mem_product] at hp
        rw [Prod.fst_swap, Prod.snd_swap, ← hf _ hp.1 _ hp.2, two_nsmul]
    _ = 2 • ∑ b ∈ s, ∑ a ∈ s with a < b, f a b := by
        rw [sum_nsmul, sum_filter, sum_product_right]
        simp_rw [sum_filter]

/-- The sum of `g (max a₁ a₂)` over the ordered pairs of distinct elements of a finite set `s` in a
linear order is twice the sum over `a ∈ s` of `g a`, taken once for each element of `s` below
`a`. -/
theorem sum_sum_filter_ne_max_eq {ι M : Type*} [LinearOrder ι] [AddCommMonoid M]
    (s : Finset ι) (g : ι → M) :
    ∑ a₁ ∈ s, ∑ a₂ ∈ s with a₂ ≠ a₁, g (max a₁ a₂) = 2 • ∑ a ∈ s, #{b ∈ s | b < a} • g a := by
  rw [sum_sum_filter_ne_eq_two_nsmul_sum_sum_filter_lt s (fun a b ↦ g (max a b))
    fun i _ j _ ↦ by rw [max_comm]]
  refine congr_arg _ (sum_congr rfl fun a _ ↦ ?_)
  rw [← sum_const]
  exact sum_congr rfl fun b hb ↦ by rw [max_eq_right (mem_filter.1 hb).2.le]

/-- A symmetric double sum over the off-diagonal pairs is twice its sum over the strictly
increasing pairs. -/
theorem sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [LocallyFiniteOrderTop ι] [AddCommMonoid M] (f : ι → ι → M)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ univ.erase i, f i j = 2 • ∑ i, ∑ j ∈ Ioi i, f i j := by
  simp_rw [← filter_ne', sum_sum_filter_ne_eq_two_nsmul_sum_sum_filter_lt univ f
    fun i _ j _ ↦ hf i j, filter_gt_eq_Iio]
  rw [sum_sum_Iio_eq_sum_sum_Ioi fun i j ↦ f j i]

/-- Expanding a product of two sums over the same finite set `s` in a linear order into the
diagonal terms and the strictly increasing pairs `i < j`. -/
theorem sum_mul_sum_eq_sum_add_sum_filter_lt {ι R : Type*} [LinearOrder ι]
    [NonUnitalNonAssocSemiring R] (s : Finset ι) (f g : ι → R) :
    (∑ i ∈ s, f i) * (∑ j ∈ s, g j) =
      (∑ i ∈ s, f i * g i) + ∑ i ∈ s, ∑ j ∈ s with i < j, (f i * g j + f j * g i) := by
  rw [sum_mul_sum, ← sum_product', Finset.sum_product_self_eq_sum_diag_add_sum_lt_add_swap]
  congr 1
  simp [Finset.sum_filter, Finset.sum_product]

/-- Inserting an element `k` above every element of `s` adds to a product over the strictly
increasing pairs of `s` only the factors `f i k`, for `i ∈ s`. -/
@[to_additive /-- Inserting an element `k` above every element of `s` adds to a sum over the
strictly increasing pairs of `s` only the terms `f i k`, for `i ∈ s`. -/]
theorem prod_prod_filter_lt_insert_of_forall_lt {ι M : Type*} [LinearOrder ι] [CommMonoid M]
    {s : Finset ι} {k : ι} (hk : ∀ i ∈ s, i < k) (f : ι → ι → M) :
    ∏ i ∈ insert k s, ∏ j ∈ insert k s with i < j, f i j =
      (∏ i ∈ s, f i k) * ∏ i ∈ s, ∏ j ∈ s with i < j, f i j := by
  have hks : k ∉ s := fun h ↦ (hk k h).false
  rw [prod_insert hks]
  simp only [filter_insert, lt_irrefl, ↓reduceIte]
  rw [filter_eq_empty_iff.mpr fun j hj ↦ (hk j hj).not_gt, prod_empty, one_mul,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i hi ↦ by simp [hk i hi, hks]

end Finset
