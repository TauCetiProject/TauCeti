/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Fintype

/-!
# Multisets and finite types

Mathlib coerces a multiset `m` to the type of its elements, where an element is a value of `m`
together with an occurrence index below its multiplicity. When `m` has no duplicates every value
occurs once, so an element is determined by its value: this file records that the coercion to
the ambient type is injective exactly when `m` has no duplicates
(`Multiset.nodup_iff_injective_coe`). It also records that the occurrence index of an element is
below the multiplicity of its value.

The file also records that reindexing a family along a bijection preserves the multiset of its
values (`Multiset.map_univ_val_eq_of_equiv`) and describes the two-element submultisets of
`s.val.map f` for a finite set `s`: they are the pairs of values of `f` at two distinct indices in
`s` (`Multiset.cons_le_map_val_iff`). A condition on ordered pairs of entries at distinct indices
therefore depends only on the multiset of values of the family.
-/

public section

namespace Multiset

/-- **Reindexing preserves the multiset of values.** If an equivalence `e : α ≃ β` matches the
values of `f : α → γ` with those of `g : β → γ`, then the multisets of values of `f` and `g`
agree. -/
theorem map_univ_val_eq_of_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ} (e : α ≃ β) (h : ∀ a, f a = g (e a)) :
    Finset.univ.val.map f = Finset.univ.val.map g := by
  have hf : f = g ∘ e := funext h
  rw [hf, ← Multiset.map_map, Multiset.map_univ_val_equiv]

variable {α : Type*} [DecidableEq α] {m : Multiset α}

/-- The occurrence index `j` of an element `⟨a, j⟩` of a multiset is below the multiplicity of
`a`. -/
theorem ToType.add_one_le_count (i : m.ToType) : (i.2 : ℕ) + 1 ≤ m.count i.1 :=
  Nat.succ_le_of_lt i.2.isLt

/-- A multiset has no duplicates exactly when an element of its coercion to a type is
determined by its value. -/
theorem nodup_iff_injective_coe : m.Nodup ↔ Function.Injective fun x : m ↦ (x : α) := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ nodup_iff_count_le_one.2 fun a ↦ ?_⟩
  · apply (coeEmbedding m).injective
    have hx := x.2.isLt
    have hy := y.2.isLt
    simp only [count_eq_one_of_mem h coe_mem] at hx hy
    simp only [coeEmbedding_apply, Prod.mk.injEq]
    exact ⟨hxy, by lia⟩
  · by_contra! ha
    have h01 := @h (m.mkToType a ⟨0, by lia⟩) (m.mkToType a ⟨1, ha⟩) rfl
    simpa using congrArg (fun x : m ↦ (x.2 : ℕ)) h01

/-- **Pairs of entries at distinct indices.** For a family `f` and a finite set of indices `s`,
the two-element multiset `{a, b}` lies below the multiset of values of `f` on `s` exactly when `a`
and `b` are the values of `f` at two distinct indices in `s`. -/
theorem cons_le_map_val_iff {ι β : Type*} {s : Finset ι} {f : ι → β} {a b : β} :
    a ::ₘ {b} ≤ s.val.map f ↔ ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i = a ∧ f j = b := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_of_le h (mem_cons_self _ _))
    rw [← cons_erase (mem_map_of_mem f hi), cons_le_cons_iff, ← map_erase_of_mem f _ hi,
      singleton_le] at h
    obtain ⟨j, hj, rfl⟩ := mem_map.1 h
    obtain ⟨hji, hj⟩ := s.nodup.mem_erase_iff.1 hj
    exact ⟨i, hi, j, hj, hji.symm, rfl, rfl⟩
  · rintro ⟨i, hi, j, hj, hij, rfl, rfl⟩
    have hle : i ::ₘ {j} ≤ s.val :=
      (le_iff_subset (nodup_cons.2 ⟨by simpa using hij, nodup_singleton j⟩)).2
        (cons_subset.2 ⟨hi, singleton_subset.2 hj⟩)
    simpa using map_le_map (f := f) hle

end Multiset
