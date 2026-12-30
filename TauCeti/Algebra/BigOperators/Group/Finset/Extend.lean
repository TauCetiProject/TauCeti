/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Products and sums over an extension by one or zero

Mathlib's `Finset.prod_extend_one` evaluates the product of an extension `Function.extend e x 1` of
a family `x` along a map `e`. Here the values of the extension are first put into a function `F` of
the index and the value, as for the weights of a linear combination. Both results assume that `F` is
trivial at the extended value: `F j 1 = 1` for products and `F j 0 = 0` for sums.

## Main results

* `Function.Injective.prod_comp_extend_one` (`Function.Injective.sum_comp_extend_zero`): a product
  of terms `F j (Function.extend e x 1 j)` over `s` is the product of the terms `F (e i) (x i)` over
  the indices `i` with `e i ∈ s`.
* `Function.Injective.prod_comp_extend_one_of_forall_mem`
  (`Function.Injective.sum_comp_extend_zero_of_forall_mem`): it is the product over all indices if
  `x i = 1` whenever `e i ∉ s`.
-/

public section

open Finset

variable {ι κ R M : Type*} [Fintype ι] [One R] [CommMonoid M] {e : ι → κ}

/-- Let `e` be an injection and `F j 1 = 1` for all `j ∈ s`. The product over `s` of the terms
`F j (Function.extend e x 1 j)` is the product over the indices that `e` maps into `s`. -/
@[to_additive /-- Let `e` be an injection and `F j 0 = 0` for all `j ∈ s`. The sum over `s` of the
terms `F j (Function.extend e x 0 j)` is the sum over the indices that `e` maps into `s`. -/]
theorem Function.Injective.prod_comp_extend_one (he : Function.Injective e) (s : Finset κ)
    [DecidablePred fun i ↦ e i ∈ s] (x : ι → R) (F : κ → R → M) (hF : ∀ j ∈ s, F j 1 = 1) :
    ∏ j ∈ s, F j (Function.extend e x 1 j) = ∏ i with e i ∈ s, F (e i) (x i) := by
  have hbij : Set.BijOn e ({i | e i ∈ s} : Finset ι) (s ∩ Set.range e) :=
    ⟨fun i hi ↦ ⟨by simpa using hi, Set.mem_range_self i⟩, he.injOn, by
      rintro _ ⟨hj, i, rfl⟩
      exact ⟨i, by simpa using hj, rfl⟩⟩
  rw [← prod_extend_one (he.factorsThrough fun i ↦ F (e i) (x i)) hbij]
  refine prod_congr rfl fun j hj ↦ ?_
  by_cases h : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := h
    rw [he.extend_apply, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Pi.one_apply, Pi.one_apply,
      hF j hj]

/-- Let `e` be an injection and `F j 1 = 1` for all `j`. If `e` maps every index `i` with `x i ≠ 1`
into `s`, the product over `s` of the terms `F j (Function.extend e x 1 j)` is the product over all
indices. -/
@[to_additive /-- Let `e` be an injection and `F j 0 = 0` for all `j`. If `e` maps every index `i`
with `x i ≠ 0` into `s`, the sum over `s` of the terms `F j (Function.extend e x 0 j)` is the sum
over all indices. -/]
theorem Function.Injective.prod_comp_extend_one_of_forall_mem (he : Function.Injective e)
    {s : Finset κ} {x : ι → R} (hx : ∀ i, x i ≠ 1 → e i ∈ s) (F : κ → R → M)
    (hF : ∀ j, F j 1 = 1) :
    ∏ j ∈ s, F j (Function.extend e x 1 j) = ∏ i, F (e i) (x i) := by
  classical
  rw [he.prod_comp_extend_one s x F fun j _ ↦ hF j,
    prod_filter_of_ne fun i _ h ↦ hx i fun h1 ↦ h (by rw [h1, hF])]
