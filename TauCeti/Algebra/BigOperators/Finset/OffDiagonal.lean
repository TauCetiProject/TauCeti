/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Even

/-!
# Off-diagonal sums of symmetric and antisymmetric functions

All three results are stated for products in a commutative monoid
(`Finset.isSquare_prod_prod_erase`, `Finset.prod_prod_erase_eq_one`,
`Finset.prod_prod_eq_one_of_diag`) and transferred to sums by `to_additive`; the additive forms
are described below.

The off-diagonal sum of `f : α → α → M` over a finite set `s` is
`∑ i ∈ s, ∑ j ∈ s.erase i, f i j`: every ordered pair of distinct elements of `s` contributes
once. When `f` is symmetric the two members of each unordered pair contribute equal terms, so the
whole sum is even; this is `Finset.even_sum_sum_erase`, proved by induction on `s`. When `f` is
antisymmetric the two contributions cancel, so the whole sum vanishes; this is
`Finset.sum_sum_erase_eq_zero`, proved by pairing each ordered pair with its transpose. If the
diagonal terms vanish too, then so does the full double sum (`Finset.sum_sum_eq_zero_of_diag`).

## Main results

* `Finset.even_sum_sum_erase`: the off-diagonal sum of a symmetric function over a finite set is
  even.
* `Finset.sum_sum_erase_eq_zero`: the off-diagonal sum of an antisymmetric function over a finite
  set vanishes.
* `Finset.sum_sum_eq_zero_of_diag`: the full double sum of an antisymmetric function vanishing on
  the diagonal vanishes.
-/

public section

namespace Finset

/-- **The off-diagonal product of a symmetric function is a square.** The ordered pairs of
distinct elements of `s` come in transposed couples contributing equal factors, so `f` need only
be symmetric on `s`. -/
@[to_additive /-- **The off-diagonal sum of a symmetric function is even.** The ordered pairs of
distinct elements of `s` come in transposed couples contributing equal terms, so `f` need only be
symmetric on `s`. -/]
theorem isSquare_prod_prod_erase {α M : Type*} [DecidableEq α] [CommMonoid M] {f : α → α → M}
    (s : Finset α) (hf : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i) :
    IsSquare (∏ i ∈ s, ∏ j ∈ s.erase i, f i j) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hstep : ∀ i ∈ s, ∏ j ∈ (insert a s).erase i, f i j = f i a * ∏ j ∈ s.erase i, f i j := by
      intro i hi
      have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [erase_insert_of_ne hai,
        prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
    rw [prod_insert ha, erase_insert ha, prod_congr rfl hstep,
      prod_mul_distrib, ← mul_assoc]
    refine IsSquare.mul ?_ (ih fun i hi j hj ↦
      hf i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    rw [prod_congr rfl fun i hi ↦
      hf i (mem_insert_of_mem hi) a (mem_insert_self a s)]
    exact ⟨_, rfl⟩

/-- **The off-diagonal product of an antisymmetric function is trivial.** The ordered pairs of
distinct elements of `s` come in transposed couples contributing mutually inverse factors, so `f`
need only be antisymmetric off the diagonal of `s`. -/
@[to_additive /-- **The off-diagonal sum of an antisymmetric function vanishes.** The ordered
pairs of distinct elements of `s` come in transposed couples contributing opposite terms, so `f`
need only be antisymmetric off the diagonal of `s`. -/]
theorem prod_prod_erase_eq_one {α M : Type*} [DecidableEq α] [CommMonoid M] {f : α → α → M}
    (s : Finset α) (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j * f j i = 1) :
    ∏ i ∈ s, ∏ j ∈ s.erase i, f i j = 1 := by
  rw [prod_sigma']
  refine prod_involution (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [mem_sigma, mem_erase] at hx
    exact hf i hx.1 j hx.2.2 (Ne.symm hx.2.1)
  · rintro ⟨i, j⟩ hx _ h
    simp only [mem_sigma, mem_erase] at hx
    exact hx.2.1 (congrArg Sigma.fst h)
  · rintro ⟨i, j⟩ hx
    simp only [mem_sigma, mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
  · rintro ⟨i, j⟩ _
    rfl

/-- **The double product of an antisymmetric function trivial on the diagonal is trivial.** The
diagonal factors are `1`, and the off-diagonal product is `1` by
`Finset.prod_prod_erase_eq_one`. -/
@[to_additive /-- **The double sum of an antisymmetric function vanishing on the diagonal
vanishes.** The diagonal terms are zero, and the off-diagonal sum vanishes by
`Finset.sum_sum_erase_eq_zero`. -/]
theorem prod_prod_eq_one_of_diag {α M : Type*} [CommMonoid M] {f : α → α → M} (s : Finset α)
    (hdiag : ∀ i ∈ s, f i i = 1) (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j * f j i = 1) :
    ∏ i ∈ s, ∏ j ∈ s, f i j = 1 := by
  classical
  rw [← s.prod_prod_erase_eq_one hf]
  exact prod_congr rfl fun i hi ↦ by rw [← mul_prod_erase s _ hi, hdiag i hi, one_mul]

end Finset
