/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Colex

/-!
# Pointwise domination and the colexicographic order

Let `s t : α → ι` be maps from a finite type into a linear order, with `t` injective. If `s` lies
pointwise below `t`, then the image of `s` lies below the image of `t` in the colexicographic order.
Indeed, if the image of `t` were colex-smaller, let `a` be the largest element of the symmetric
difference; it lies in the image of `s` only. Every value of `t` at least `a` is then a value of
`s`, so the image of `s` has more elements at least `a` than the image of `t`. But every index at
which `s` is at least `a` is one at which `t` is, and `t` is injective.

The image of a non-injective `t` can be colex-smaller: for `s = (0, 1)` and `t = (1, 1)` the image
`{1}` of `t` is colex-smaller than the image `{0, 1}` of `s`.

This is the combinatorial step showing that compound matrices of upper triangular matrices are
upper triangular for the colexicographic order on subsets
(`Matrix.IsUpperTriangular.compound_apply_eq_zero`).

## Main results

* `Finset.Colex.toColex_image_le_toColex_image_of_le`: if `s` lies pointwise below an injective
  `t`, the image of `s` lies below the image of `t` in the colexicographic order.
-/

public section

open Finset

namespace Finset.Colex

variable {α ι : Type*} [Fintype α] [LinearOrder ι] {s t : α → ι}

/-- If `s t : α → ι` are maps from a finite type with `t` injective and `s i ≤ t i` for every `i`,
then the image of `s` is at most the image of `t` in the colexicographic order. -/
theorem toColex_image_le_toColex_image_of_le (ht : t.Injective) (h : ∀ i, s i ≤ t i) :
    toColex (univ.image s) ≤ toColex (univ.image t) := by
  classical
  by_contra hlt
  obtain ⟨a, has, hat, hmax⟩ := toColex_lt_toColex_iff_exists_forall_lt.1 (not_le.1 hlt)
  -- Every value of `t` at least `a` is a value of `s`, and so is `a`, which is no value of `t`.
  have himg : #{x ∈ univ.image t | a ≤ x} < #{x ∈ univ.image s | a ≤ x} := by
    refine card_lt_card ((ssubset_iff_of_subset fun x hx ↦ ?_).2 ⟨a, ?_, fun ha ↦ ?_⟩)
    · rw [mem_filter] at hx ⊢
      refine ⟨?_, hx.2⟩
      by_contra hn
      exact (hmax x hx.1 hn).not_ge hx.2
    · exact mem_filter.2 ⟨has, le_rfl⟩
    · exact hat (mem_filter.1 ha).1
  -- Every index at which `s` is at least `a` is one at which `t` is.
  have hidx : #{i | a ≤ s i} ≤ #{i | a ≤ t i} := card_le_card fun i hi ↦ by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.trans (h i)
  have hs : #{x ∈ univ.image s | a ≤ x} ≤ #{i | a ≤ s i} := by
    rw [filter_image]
    exact card_image_le
  have ht' : #{x ∈ univ.image t | a ≤ x} = #{i | a ≤ t i} := by
    rw [filter_image, card_image_of_injective _ ht]
  omega

end Finset.Colex
