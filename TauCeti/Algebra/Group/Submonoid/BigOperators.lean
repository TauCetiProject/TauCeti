/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite products in submonoids

In a commutative monoid, the supremum of a family of submonoids consists of the finite products of
elements of the members. This is the finitely indexed multiplicative form of
`AddSubmonoid.mem_iSup_iff_exists_dfinsupp`, which writes the elements of a supremum of additive
submonoids as sums of finitely supported dependent functions.

The product of a multiset `s` lies in a submonoid as soon as it contains the power `a ^ s.count a`
of each `a ∈ s`; the elements `a` themselves need not lie in it.

If all `a i` lie in a submonoid `P`, then any two products `∏ a i ^ v i` and `∏ a i ^ w i`, the
first with positive exponents, are comparable up to `P`: a positive power of the first is a multiple
of the second by an element of `P`.

## Main results

* `Submonoid.mem_iSup_iff_exists_prod`, `AddSubmonoid.mem_iSup_iff_exists_sum`: the elements of
  the supremum of a family of submonoids are the finite products, or sums, of elements of the
  members.
* `multiset_prod_mem_of_pow_count_mem`: if `a ^ s.count a ∈ S` for every `a ∈ s`,
  then `s.prod ∈ S`. The additive form is `multiset_sum_mem_of_count_nsmul_mem`.
* `Submonoid.exists_mem_prod_pow_pow_eq_mul`, `AddSubmonoid.exists_mem_nsmul_sum_nsmul_eq_add`: a
  positive power of a product of positive powers of elements of a submonoid is a multiple, by an
  element of the submonoid, of any other product of powers of the same elements.
-/

public section

/-- **The product of a multiset lies in a submonoid** if each power `a ^ s.count a` of an element
of `s` by its multiplicity does. -/
@[to_additive multiset_sum_mem_of_count_nsmul_mem
/-- **The sum of a multiset lies in an additive submonoid** if each multiple `s.count a • a`
of an element of `s` by its multiplicity does. -/]
theorem multiset_prod_mem_of_pow_count_mem {B M : Type*} [CommMonoid M]
    [DecidableEq M] [SetLike B M] [SubmonoidClass B M] {S : B} (s : Multiset M)
    (h : ∀ a ∈ s, a ^ s.count a ∈ S) : s.prod ∈ S := by
  rw [Finset.prod_multiset_count]
  exact prod_mem fun a ha => h a (Multiset.mem_toFinset.mp ha)

namespace Submonoid

/-- In a commutative monoid, an element lies in the supremum of a family of submonoids exactly when
it is a finite product of elements of the members. -/
@[to_additive /-- In an additive commutative monoid, an element lies in the supremum of a family of
additive submonoids exactly when it is a finite sum of elements of the members. -/]
theorem mem_iSup_iff_exists_prod {M ι : Type*} [CommMonoid M] {P : ι → Submonoid M} {x : M} :
    x ∈ ⨆ i, P i ↔ ∃ (s : Finset ι) (g : ι → M), (∀ i, g i ∈ P i) ∧ ∏ i ∈ s, g i = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨s, g, hg, hx⟩ ↦ hx ▸ prod_mem _ fun i _ ↦ mem_iSup_of_mem i (hg i)⟩
  suffices h : ∃ g : ι → M, (Function.mulSupport g).Finite ∧ (∀ i, g i ∈ P i) ∧ ∏ᶠ i, g i = x by
    obtain ⟨g, hg, hgP, rfl⟩ := h
    exact ⟨hg.toFinset, g, hgP, (finprod_eq_prod g hg).symm⟩
  induction hx using iSup_induction' with
  | mem i y hy =>
    refine ⟨Pi.mulSingle i y, (Set.finite_singleton i).subset Pi.mulSupport_mulSingle_subset,
      fun j ↦ ?_, (finprod_eq_single _ i fun j hj ↦ Pi.mulSingle_eq_of_ne hj _).trans
        (Pi.mulSingle_eq_same i _)⟩
    rcases eq_or_ne j i with rfl | hj
    · simpa using hy
    · simp [hj]
  | one => exact ⟨1, by simp, fun _ ↦ one_mem _, finprod_one⟩
  | mul y z _ _ hy hz =>
    obtain ⟨g, hg, hgP, rfl⟩ := hy
    obtain ⟨g', hg', hgP', rfl⟩ := hz
    exact ⟨g * g', (hg.union hg').subset (Function.mulSupport_mul g g'),
      fun i ↦ mul_mem (hgP i) (hgP' i), finprod_mul_distrib hg hg'⟩

/-- Let the elements `a i`, for `i` in a finite set `s`, lie in a submonoid `P`. Then some positive
power of a product `∏ i ∈ s, a i ^ v i` with positive exponents is the product of any other
`∏ i ∈ s, a i ^ w i` and an element of `P`. -/
@[to_additive exists_mem_nsmul_sum_nsmul_eq_add
/-- Let the elements `a i`, for `i` in a finite set `s`, lie in an additive submonoid `P`. Then some
positive multiple of a sum `∑ i ∈ s, v i • a i` with positive coefficients is the sum of any other
`∑ i ∈ s, w i • a i` and an element of `P`. -/]
theorem exists_mem_prod_pow_pow_eq_mul {M ι : Type*} [CommMonoid M] (P : Submonoid M)
    {s : Finset ι} {a : ι → M} {v : ι → ℕ} (w : ι → ℕ) (hv : ∀ i ∈ s, 0 < v i)
    (ha : ∀ i ∈ s, a i ∈ P) :
    ∃ n : ℕ, 0 < n ∧ ∃ b ∈ P, (∏ i ∈ s, a i ^ v i) ^ n = (∏ i ∈ s, a i ^ w i) * b := by
  refine ⟨s.sup w + 1, Nat.succ_pos _, ∏ i ∈ s, a i ^ (v i * (s.sup w + 1) - w i),
    P.prod_mem fun i hi ↦ P.pow_mem (ha i hi) _, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← pow_mul, ← pow_add, Nat.add_sub_cancel']
  exact ((Finset.le_sup hi).trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (hv i hi))

end Submonoid
