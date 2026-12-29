/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Set.Piecewise

/-!
# Finite products and sums of piecewise and updated functions

* `Finset.prod_update_mul_of_mem` / `Finset.sum_update_add_of_mem`: modifying a single coordinate
  `k ∈ s` of a function by multiplying by `m` (or adding `m`) multiplies the product over `s` by
  `m` (or increases the sum over `s` by `m`).
* `Finset.prod_update_mul_apply_of_mem` / `Finset.sum_update_add_apply_of_mem`: replacing a single
  coordinate `k ∈ s` of a function by `b` and multiplying by (or adding) its old value multiplies
  the product over `s` by `b` (or adds `b` to the sum over `s`).
* `Finset.prod_update_inv` / `Finset.sum_update_neg`: inverting (or negating) a single coordinate
  `k` of a function divides the product over `s` by `f k ^ 2` (or lowers the sum over `s` by
  `2 • f k`) when `k ∈ s`, and leaves it unchanged otherwise.
* `Finset.prod_comp_piecewise_const` / `Finset.sum_comp_piecewise_const`: the product of `f (v i)`
  over `s` after replacing the value `c` of `v` by `d` on a set of indices.
* `Finset.prod_piecewise_mul_prod_piecewise` / `Finset.sum_piecewise_add_sum_piecewise`: the
  products of the two complementary piecewise selections from `f` and `g` multiply to the product
  of `f` times the product of `g`.
* `Finset.prod_prod_ite_mul_pow`: splits a weighted double product of two singleton-supported
  factors into one product per selected index, using `Finset.prod_comm` and `Finset.prod_ite_eq'`.
  The indices may coincide, and an index outside the outer finset contributes `1`.
* `Finset.sum_sum_ite_mem_and_mem`: restricts a double sum to the two finsets that guard its
  summands.
-/

public section

namespace Finset

/-- Multiplying coordinate `k ∈ s` by `m` multiplies the product over `s` by `m`. -/
@[to_additive /-- Adding `m` at coordinate `k ∈ s` increases the sum over `s` by `m`. -/]
theorem prod_update_mul_of_mem {ι M : Type*} [DecidableEq ι] [CommMonoid M]
    {s : Finset ι} {k : ι} (hk : k ∈ s) (d : ι → M) (m : M) :
    ∏ i ∈ s, Function.update d k (d k * m) i = (∏ i ∈ s, d i) * m := by
  rw [Finset.prod_update_of_mem hk, Finset.sdiff_singleton_eq_erase, mul_right_comm,
    Finset.mul_prod_erase s d hk]

/-- Replacing coordinate `k ∈ s` of `f` by `b` and multiplying by the old value `f k` multiplies
the product over `s` by `b`. -/
@[to_additive /-- Replacing coordinate `k ∈ s` of `f` by `b` and adding the old value `f k` adds
`b` to the sum over `s`. -/]
theorem prod_update_mul_apply_of_mem {ι M : Type*} [DecidableEq ι] [CommMonoid M]
    {s : Finset ι} {k : ι} (hk : k ∈ s) (f : ι → M) (b : M) :
    (∏ i ∈ s, Function.update f k b i) * f k = (∏ i ∈ s, f i) * b := by
  rw [Finset.prod_update_of_mem hk, Finset.sdiff_singleton_eq_erase, ← Finset.prod_erase_mul s f hk,
    mul_comm b, mul_right_comm]

/-- Inverting coordinate `k` of `f` divides the product over `s` by `f k ^ 2` when `k ∈ s`, and
leaves it unchanged otherwise. -/
@[to_additive /-- Changing the sign of coordinate `k` of `f` lowers the sum over `s` by `2 • f k`
when `k ∈ s`, and leaves it unchanged otherwise. -/]
theorem prod_update_inv {ι M : Type*} [DecidableEq ι] [CommGroup M]
    (f : ι → M) (k : ι) (s : Finset ι) :
    ∏ i ∈ s, Function.update f k (f k)⁻¹ i = (∏ i ∈ s, f i) / if k ∈ s then f k ^ 2 else 1 := by
  split_ifs with hk
  · rw [eq_div_iff_mul_eq', pow_two, ← mul_assoc, prod_update_mul_apply_of_mem hk,
      inv_mul_cancel_right]
  · rw [Finset.prod_update_of_notMem hk, div_one]

/-- If the value `c` of `v` is replaced by `d` at the indices in `A`, the product of the `f (v i)`
over `s` is the product over the indices where `v` is not `c`, times one factor `f c` for each
remaining index with value `c` and one factor `f d` for each index in `A`. For `f = X` this is the
monomial of a word some of whose letters `c` are replaced by `d`. -/
@[to_additive /-- If the value `c` of `v` is replaced by `d` at the indices in `A`, the sum of the
`f (v i)` over `s` is the sum over the indices where `v` is not `c`, plus one term `f c` for each
remaining index with value `c` and one term `f d` for each index in `A`. -/]
theorem prod_comp_piecewise_const {ι α M : Type*} [DecidableEq ι] [DecidableEq α] [CommMonoid M]
    (f : α → M) {c : α} (d : α) {s A : Finset ι} {v : ι → α} (hA : A ⊆ {i ∈ s | v i = c}) :
    ∏ i ∈ s, f (A.piecewise (fun _ ↦ d) v i) =
      (∏ i ∈ s with v i ≠ c, f (v i)) * (f c ^ #({i ∈ s | v i = c} \ A) * f d ^ #A) := by
  rw [← prod_filter_not_mul_prod_filter s (fun i ↦ v i = c), ← prod_sdiff hA]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    rw [piecewise_eq_of_notMem _ _ _
      fun h ↦ (mem_filter.mp hi).2 (mem_filter.mp (hA h)).2]
  · rw [← prod_const, ← prod_const]
    congr 1 <;> refine prod_congr rfl fun i hi ↦ ?_
    · have hi := mem_sdiff.mp hi
      rw [piecewise_eq_of_notMem _ _ _ hi.2, (mem_filter.mp hi.1).2]
    · rw [piecewise_eq_of_mem _ _ _ hi]

/-- The product of the function equal to `f` on `s` and to `g` off `s`, times the product of the
function equal to `g` on `s` and to `f` off `s`, is the product of `f` times the product of `g`. -/
@[to_additive /-- The sum of the function equal to `f` on `s` and to `g` off `s`, plus the sum of
the function equal to `g` on `s` and to `f` off `s`, is the sum of `f` plus the sum of `g`. -/]
theorem prod_piecewise_mul_prod_piecewise {ι M : Type*} [CommMonoid M] (t : Finset ι) (s : Set ι)
    [∀ i, Decidable (i ∈ s)] (f g : ι → M) :
    (∏ i ∈ t, s.piecewise f g i) * ∏ i ∈ t, s.piecewise g f i =
      (∏ i ∈ t, f i) * ∏ i ∈ t, g i := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · rw [Set.piecewise_eq_of_mem _ _ _ hi, Set.piecewise_eq_of_mem _ _ _ hi]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hi, Set.piecewise_eq_of_notMem _ _ _ hi, mul_comm]

/-- The double product of two weighted singleton-supported factors splits into one
product for each selected index that belongs to `s`, even if the indices coincide. -/
theorem prod_prod_ite_mul_pow {M ι κ : Type*} [CommMonoid M] [DecidableEq ι]
    (s : Finset ι) (t : Finset κ) (u v : ι) (f g : κ → M) (a : ι → κ → ℕ) :
    (∏ i ∈ s, ∏ j ∈ t, ((if i = u then f j else 1) * (if i = v then g j else 1)) ^ a i j) =
      (if u ∈ s then ∏ j ∈ t, f j ^ a u j else 1) *
      (if v ∈ s then ∏ j ∈ t, g j ^ a v j else 1) := by
  rw [prod_comm]
  simp_rw [mul_pow, prod_mul_distrib, ite_pow, one_pow, prod_ite_eq', prod_ite_irrel,
    prod_const_one]

/-- A double sum whose summands vanish outside a rectangle of two finsets can be restricted
to those finsets. -/
theorem sum_sum_ite_mem_and_mem {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (t : Finset κ) [DecidablePred (· ∈ s)] [DecidablePred (· ∈ t)] (f : ι → κ → M) :
    (∑ i, ∑ j, if i ∈ s ∧ j ∈ t then f i j else 0) = ∑ i ∈ s, ∑ j ∈ t, f i j := by
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem_eq]

end Finset
