/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finsupp.WellFounded

/-!
# Comparisons and well-foundedness for the colexicographic order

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

When the index type is well-ordered, so is the set of its finite subsets with the colexicographic
order: the indicator function embeds it into the finitely supported functions to `ℕ`. This allows
inductions on leading terms in exterior algebras of infinite rank. Comparisons after inserting an
index, used in such inductions, are recorded as well.

## Main results

* `Finset.Colex.toColex_image_le_toColex_image_of_le`: if `s` lies pointwise below an injective
  `t`, the image of `s` lies below the image of `t` in the colexicographic order.
* `Finset.Colex.instWellFoundedLT`: the colexicographic order on the finite subsets of a
  well-order is well-founded.
* `Finset.Colex.toColex_insert_lt_toColex_insert`,
  `Finset.Colex.toColex_insert_lt_toColex_insert_of_lt`: strict comparisons after inserting the same
  index, or a smaller and a larger one.
* `Finset.Colex.toColex_map_toDual_compl_lt_iff`: for the reversed order on a finite linear order,
  the colexicographic order on complements compares two sets by the smallest element that lies in
  only one of them.
-/

public section

open Finset OrderDual
open scoped symmDiff

namespace Finset.Colex

section Pointwise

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

end Pointwise

variable {ι : Type*} [LinearOrder ι]

/-- **The colexicographic order on finite sets of a well-order is a well-order.** -/
instance instWellFoundedLT [WellFoundedLT ι] : WellFoundedLT (Colex (Finset ι)) := by
  classical
  -- The indicator function embeds `Colex (Finset ι)` into `Colex (ι →₀ ℕ)`.
  let f : Colex (Finset ι) → Colex (ι →₀ ℕ) :=
    fun s ↦ toColex (Finsupp.indicator (ofColex s) fun _ _ ↦ 1)
  have hf {s t : Colex (Finset ι)} (h : s < t) : f s < f t := by
    obtain ⟨hne, hmem⟩ := lt_iff_max'_mem.1 h
    set a := (ofColex s ∆ ofColex t).max' (symmDiff_nonempty.2 (ofColex_inj.not.2 hne))
    have has : a ∉ ofColex s :=
      ((mem_symmDiff.1 (max'_mem _ _)).resolve_left fun h ↦ h.2 hmem).2
    refine Finsupp.Colex.lt_iff.2 ⟨a, fun j hj ↦ ?_, ?_⟩
    · have hj' : j ∈ ofColex s ↔ j ∈ ofColex t := by
        by_contra hn
        exact (le_max' _ j (mem_symmDiff.2 (by tauto))).not_gt hj
      simp [f, Finsupp.indicator_apply, hj']
    · have hat : a ∈ ofColex t := hmem
      simp [f, Finsupp.indicator_apply, has, hat]
  exact StrictMono.wellFoundedLT (f := f) fun _ _ ↦ hf

/-- Inserting an index `m ∉ t` into `s` and `t` preserves the strict comparison `s < t` in the
colexicographic order. -/
theorem toColex_insert_lt_toColex_insert {s t : Finset ι} {m : ι} (hm : m ∉ t)
    (h : toColex s < toColex t) : toColex (insert m s) < toColex (insert m t) := by
  obtain ⟨a, hat, has, hmax⟩ := toColex_lt_toColex_iff_exists_forall_lt.1 h
  refine toColex_lt_toColex_iff_exists_forall_lt.2 ⟨a, mem_insert_of_mem hat, ?_, ?_⟩
  · simp [has, ne_of_mem_of_not_mem hat hm]
  · intro b hb hb'
    simp only [mem_insert, not_or] at hb hb'
    exact hmax b (hb.resolve_left hb'.1) hb'.2

/-- If `s ≤ t` in the colexicographic order and `j < i ∉ t`, then `insert j s < insert i t`. -/
theorem toColex_insert_lt_toColex_insert_of_lt {s t : Finset ι} {i j : ι} (hji : j < i)
    (hi : i ∉ t) (h : toColex s ≤ toColex t) : toColex (insert j s) < toColex (insert i t) := by
  rcases h.eq_or_lt with h | h
  · obtain rfl := toColex_inj.1 h
    exact toColex_lt_toColex_iff_exists_forall_lt.2 ⟨i, by simp, by simp [hi, hji.ne'], by grind⟩
  obtain ⟨a, hat, has, hmax⟩ := toColex_lt_toColex_iff_exists_forall_lt.1 h
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hat hi) with hai | hia
  · have his : i ∉ s := fun his ↦ (hmax i his hi).not_gt hai
    exact toColex_lt_toColex_iff_exists_forall_lt.2 ⟨i, by simp, by simp [his, hji.ne'], by grind⟩
  · exact toColex_lt_toColex_iff_exists_forall_lt.2 ⟨a, by simp [hat], by grind, by grind⟩

/-- The complement of `t` is smaller than the complement of `s` in the colexicographic order for the
reversed order on `ι` if and only if `t` has an element `a ∉ s` such that `s` and `t` have the same
elements less than `a`, that is, if and only if the smallest element that lies in only one of the
two sets lies in `t`. -/
theorem toColex_map_toDual_compl_lt_iff [Fintype ι] {s t : Finset ι} :
    toColex (tᶜ.map toDual.toEmbedding) < toColex (sᶜ.map toDual.toEmbedding) ↔
      ∃ a ∈ t, a ∉ s ∧ ∀ b < a, b ∈ s ↔ b ∈ t := by
  simp only [lt_iff_exists_filter_lt, Finset.ext_iff, mem_sdiff, mem_filter, mem_map_equiv,
    toDual_symm_eq, mem_compl, OrderDual.exists, OrderDual.forall, ofDual_toDual, toDual_lt_toDual]
  refine exists_congr fun a ↦ ?_
  grind

end Finset.Colex
