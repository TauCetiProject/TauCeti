/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs

/-!
# Comparing finite sums and products after removing one index

Two functions on a finite type that agree away from one index and have the same sum (or product)
agree everywhere. The result applies to any cancellative commutative monoid. Separately, dividing
the product with one factor removed by the full product leaves the inverse of that factor, and
replacing the factor at `a` by `1` gives the product over `s.erase a`, with or without `a ∈ s`.
Removing an index `j` from the subsets of a finite type that contain it is a bijection onto the
subsets that do not, which reindexes products and sums over pairs `(J, j)` with `j ∈ J`.

## Main results

* `TauCeti.eq_of_prod_eq_of_forall_ne`, `TauCeti.eq_of_sum_eq_of_forall_ne`: equality of functions
  from equality of their products (sums) and equality away from one index.
* `Finset.sum_erase_merge`, `Finset.sum_erase_merge_mul`: after removing the index `t` and adding
  the value at `t` to the value at another index `t'`, the sum is unchanged, and so is the sum of
  the products with a second function once `f t` is replaced by `f t'`.
* `Finset.prod_ite_eq_prod_erase`, `Finset.sum_ite_eq_sum_erase`: replacing the factor (term) at
  `a` by `1` (`0`) gives the product (sum) over `s.erase a`. With `Finset.sum_erase_eq_sub`, a sum
  over the indices `i ≠ a` of a finite type is the full sum minus the term at `a`.
* `Finset.prod_erase_mul_units_inv`: `(∏_{j ∈ s, j ≠ a} f j) / ∏_{j ∈ s} f j = 1 / f a` in a
  commutative monoid, when the full product and `f a` are units.
* `Finset.prod_eq_of_eq_outside_two`, `Finset.sum_eq_of_eq_outside_two`: two functions on a finite
  set that agree outside `{a, b}` and have equal products (sums) on `{a, b}` have equal products
  (sums) on the whole set.
* `Finset.prod_filter_mem_erase_eq_prod_filter_notMem_insert`,
  `Finset.sum_filter_mem_erase_eq_sum_filter_notMem_insert`: reindexing a product (sum) over the
  subsets `J` of a finite type containing `j` by the subsets `J ∖ {j}` not containing it.
* `Fintype.prod_smul_eq_smul_prod_erase_smul`, `Fintype.sum_vadd_eq_vadd_sum_erase_vadd`: scaling
  a family `x` by the product of all entries of `m` scales each `xᵢ` by `mᵢ` and by the product of
  the other entries of `m`.
-/

public section

namespace TauCeti

/-- **Two functions with equal products that agree away from one index are equal.** -/
@[to_additive /-- **Two functions with equal sums that agree away from one index are equal.** -/]
theorem eq_of_prod_eq_of_forall_ne {ι M : Type*} [Fintype ι] [CommMonoid M] [IsRightCancelMul M]
    {x y : ι → M} (hprod : ∏ R, x R = ∏ R, y R) {P : ι} (h : ∀ R ≠ P, x R = y R) : x = y := by
  funext R
  obtain rfl | hR := eq_or_ne R P
  · exact (Finset.prod_eq_prod_iff_single (Finset.mem_univ R) fun j _ ↦ h j).mp hprod
  · exact h R hR

end TauCeti

namespace Finset

/-- Replacing the factor at `a` by `1` in a product over `s` gives the product over `s.erase a`. -/
@[to_additive /-- Replacing the term at `a` by `0` in a sum over `s` gives the sum over
`s.erase a`. -/]
theorem prod_ite_eq_prod_erase {ι M : Type*} [CommMonoid M] [DecidableEq ι] (s : Finset ι) (a : ι)
    (f : ι → M) : (∏ i ∈ s, if i = a then 1 else f i) = ∏ i ∈ s.erase a, f i := by
  rw [← filter_ne', prod_filter]
  simp only [ne_eq, ite_not]

/-- **Dividing a product with one factor removed by the full product.** If `u` is a unit with
value `∏ j ∈ s, f j` and `v` is a unit with value `f a` for some `a ∈ s`, then
`(∏ j ∈ s.erase a, f j) * u⁻¹ = v⁻¹`. -/
theorem prod_erase_mul_units_inv {ι M : Type*} [CommMonoid M] [DecidableEq ι] (s : Finset ι)
    (f : ι → M) {a : ι} (h : a ∈ s) {u v : Mˣ} (hu : (u : M) = ∏ j ∈ s, f j)
    (hv : (v : M) = f a) : (∏ j ∈ s.erase a, f j) * ↑u⁻¹ = ↑v⁻¹ := by
  rw [Units.mul_inv_eq_iff_eq_mul, hu, ← mul_prod_erase s f h, ← hv, Units.inv_mul_cancel_left]

/-- Removing the index `t` and adding the value at `t` to the value at another index `t'` does not
change the sum. -/
theorem sum_erase_merge {ι M : Type*} [AddCommMonoid M] [DecidableEq ι] {A : Finset ι} {t t' : ι}
    (ht'A' : t' ∈ A.erase t) (htA : t ∈ A) (v : ι → M) :
    ∑ a ∈ A.erase t, (v a + if a = t' then v t else 0) = ∑ a ∈ A, v a := by
  rw [sum_add_distrib, ← sum_erase_add A v htA]
  simp [ht'A']

/-- Removing the index `t` and adding the coefficient at `t` to the coefficient at another index
`t'` does not change the combination of a function `f`, once `f t` is replaced by `f t'`. -/
theorem sum_erase_merge_mul {ι R : Type*} [NonUnitalNonAssocSemiring R] [DecidableEq ι]
    {A : Finset ι} {t t' : ι} (ht'A' : t' ∈ A.erase t) (v f : ι → R) :
    ∑ a ∈ A.erase t, (v a + if a = t' then v t else 0) * f a =
      ∑ a ∈ A.erase t, v a * f a + v t * f t' := by
  simp [add_mul, sum_add_distrib, ht'A']

/-- Two functions on a finite set `s` that agree outside `{a, b}` and have equal products on
`{a, b}` have equal products on `s`. -/
@[to_additive
/-- Two functions on a finite set `s` that agree outside `{a, b}` and have equal sums on
`{a, b}` have equal sums on `s`. -/]
theorem prod_eq_of_eq_outside_two {ι M : Type*} [CommMonoid M] {s : Finset ι}
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {f g : ι → M}
    (hout : ∀ i ∈ s, i ≠ a → i ≠ b → f i = g i) (hpair : f a * f b = g a * g b) :
    ∏ i ∈ s, f i = ∏ i ∈ s, g i := by
  classical
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← mul_prod_erase s f ha, ← mul_prod_erase (s.erase a) f hb',
    ← mul_prod_erase s g ha, ← mul_prod_erase (s.erase a) g hb',
    ← mul_assoc, ← mul_assoc, hpair]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [mem_erase, mem_erase] at hi
  exact hout i hi.2.2 hi.2.1 hi.1

/-- Reindexing the pairs `(J, j)` with `j ∈ J` by the pairs `(J ∖ {j}, j)`: a product over the
subsets containing `j` is a product over the subsets not containing it. -/
@[to_additive /-- Reindexing the pairs `(J, j)` with `j ∈ J` by the pairs `(J ∖ {j}, j)`: a sum
over the subsets containing `j` is a sum over the subsets not containing it. -/]
theorem prod_filter_mem_erase_eq_prod_filter_notMem_insert {ι M : Type*} [CommMonoid M]
    [Fintype ι] [DecidableEq ι] (j : ι) (f : Finset ι → Finset ι → M) :
    ∏ J ∈ univ.filter (j ∈ ·), f (J.erase j) J = ∏ J ∈ univ.filter (j ∉ ·), f J (insert j J) := by
  refine prod_nbij' (fun J ↦ J.erase j) (fun J ↦ insert j J) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro J hJ
    exact insert_erase (by simpa using hJ)
  · intro J hJ
    exact erase_insert (by simpa using hJ)
  · intro J hJ
    rw [insert_erase (by simpa using hJ)]

end Finset

namespace Fintype

/-- **Scaling by a product, one factor at a time.** Scaling a family `x` by the product
`∏ k, m k` of all entries of `m` scales each `xᵢ` by `mᵢ` and by the product of the other
entries of `m`. Over a commutative ring, this writes `(∏ k, m k) • x` as `m * y`. -/
@[to_additive /-- Translating a family `x` by the sum `∑ k, m k` of all entries of `m`
translates each `xᵢ` by `mᵢ` and by the sum of the other entries of `m`. -/]
theorem prod_smul_eq_smul_prod_erase_smul {ι M α : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid M] [SMul M α] [IsScalarTower M M α] (m : ι → M) (x : ι → α) :
    (∏ k, m k) • x = fun i ↦ m i • (∏ k ∈ Finset.univ.erase i, m k) • x i := by
  funext i
  rw [Pi.smul_apply, ← smul_assoc, smul_eq_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

end Fintype
