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

/-!
# Finite products in submonoids

In a commutative monoid, the supremum of a family of submonoids consists of the finite products of
elements of the members. This is the finitely indexed multiplicative form of
`AddSubmonoid.mem_iSup_iff_exists_dfinsupp`, which writes the elements of a supremum of additive
submonoids as sums of finitely supported dependent functions.

The product of a multiset `s` lies in a submonoid as soon as it contains the power `a ^ s.count a`
of each `a ∈ s`; the elements `a` themselves need not lie in it.

## Main results

* `Submonoid.mem_iSup_iff_exists_prod`, `AddSubmonoid.mem_iSup_iff_exists_sum`: the elements of
  the supremum of a family of submonoids are the finite products, or sums, of elements of the
  members.
* `SubmonoidClass.multiset_prod_mem_of_count_pow_mem`: if `a ^ s.count a ∈ S` for every `a ∈ s`,
  then `s.prod ∈ S`. The additive form is
  `AddSubmonoidClass.multiset_sum_mem_of_count_nsmul_mem`.
-/

public section

/-- **The product of a multiset lies in a submonoid** if each power `a ^ s.count a` of an element
of `s` by its multiplicity does. -/
@[to_additive
/-- **The sum of a multiset lies in an additive submonoid** if each multiple `s.count a • a`
of an element of `s` by its multiplicity does. -/]
theorem SubmonoidClass.multiset_prod_mem_of_count_pow_mem {B M : Type*} [CommMonoid M]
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

end Submonoid
