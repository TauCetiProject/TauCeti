/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Fintype.EquivFin

/-!
# Multisets and finite types

Mathlib coerces a multiset `m` to the type of its elements, where an element is a value of `m`
together with an occurrence index below its multiplicity. When `m` has no duplicates every value
occurs once, so an element is determined by its value: this file records that the coercion to
the ambient type is injective exactly when `m` has no duplicates
(`Multiset.nodup_iff_injective_coe`). It also records that the occurrence index of an element is
below the multiplicity of its value.

The file also records that reindexing a family along a bijection preserves the multiset of its
values (`Multiset.map_univ_val_eq_of_equiv`), and conversely that two families with the same
multiset of values differ by a bijection of their index types
(`Multiset.exists_equiv_of_map_univ_val_eq`). Every multiset whose cardinality is that of a finite
type is the multiset of values of a family on that type
(`Multiset.exists_map_univ_val_eq_of_card_eq`).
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

/-- **Families with the same multiset of values differ by a bijection**, the converse of
`Multiset.map_univ_val_eq_of_equiv`: if `f : α → γ` and `g : β → γ` take the same multiset of
values, then `g ∘ e = f` for some `e : α ≃ β`. -/
theorem exists_equiv_of_map_univ_val_eq {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ β, g ∘ e = f := by
  classical
  -- The fibres of `f` and `g` over each value have the same size, its multiplicity.
  have hcard (c : γ) : Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    have hc := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter_val, eq_comm (a := c)] using hc
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c),
    funext fun a => Equiv.ofFiberEquiv_map _ a⟩

/-- **A multiset is the multiset of values of a family on any finite type of its cardinality.** -/
theorem exists_map_univ_val_eq_of_card_eq {α β : Type*} [Fintype α] {s : Multiset β}
    (h : card s = Fintype.card α) : ∃ f : α → β, Finset.univ.val.map f = s := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  have hl : l.length = Fintype.card α := by rwa [Multiset.quot_mk_to_coe', Multiset.coe_card] at h
  refine ⟨l.get ∘ Fintype.equivFinOfCardEq hl.symm, ?_⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get,
    Multiset.quot_mk_to_coe']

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

end Multiset
