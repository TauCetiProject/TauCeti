/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Multiset.Fintype
import TauCeti.Data.Finset.Option

/-!
# Multisets and finite types

Mathlib coerces a multiset `m` to the type of its elements, where an element is a value of `m`
together with an occurrence index below its multiplicity. When `m` has no duplicates every value
occurs once, so an element is determined by its value: this file records that the coercion to
the ambient type is injective exactly when `m` has no duplicates
(`Multiset.nodup_iff_injective_coe`). It also records that the occurrence index of an element is
below the multiplicity of its value. Filtering the type by a predicate on values counts each
matching occurrence once (`Multiset.card_filter_univ_coe`).

The file also records that reindexing a family along a bijection preserves the multiset of its
values (`Multiset.map_univ_val_eq_of_equiv`, and `Multiset.coe_ofFn_comp_perm` for a permutation of
the positions of a list), and that every multiset of cardinality `n` is the
multiset of values of a family indexed by `Fin n` (`Multiset.exists_fin_univ_val_map_eq`).
One value of a family can be split off the multiset of its values
(`Multiset.map_univ_val_eq_cons_erase`), for a family indexed by `Option α` the value at `none`
(`Multiset.map_univ_val_option`).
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

/-- The multiset of values of a family `f` consists of `f a` and the values at the other
indices. -/
theorem map_univ_val_eq_cons_erase {α β : Type*} [Fintype α] [DecidableEq α] (f : α → β) (a : α) :
    Finset.univ.val.map f = f a ::ₘ (Finset.univ.erase a).val.map f := by
  rw [Finset.erase_val, ← map_cons, cons_erase (Finset.mem_univ_val a)]

/-- The multiset of values of a family indexed by `Option α` consists of its value at `none` and
its values on `α`. -/
@[simp]
theorem map_univ_val_option {α β : Type*} [Fintype α] (f : Option α → β) :
    Finset.univ.val.map f = f none ::ₘ Finset.univ.val.map (f ∘ some) := by
  classical
  rw [map_univ_val_eq_cons_erase f none, univ_option, Finset.insertNone_erase_none, Finset.map_val,
    map_map, Function.Embedding.some_apply]

/-- Permuting the positions of a list `List.ofFn f` does not change its multiset of entries. The
left-hand side is the form to which `simp` brings `Finset.univ.val.map (f ∘ σ)`. -/
@[simp]
theorem coe_ofFn_comp_perm {α : Type*} {n : ℕ} (f : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun i ↦ f (σ i) : Multiset α) = List.ofFn f :=
  coe_eq_coe.2 (σ.ofFn_comp_perm f)

/-- **Every multiset is the multiset of values of a `Fin`-indexed family.** A multiset of
cardinality `n` is the multiset of values of some `b : Fin n → α`. -/
theorem exists_fin_univ_val_map_eq {α : Type*} {s : Multiset α} {n : ℕ} (hs : card s = n) :
    ∃ b : Fin n → α, Finset.univ.val.map b = s := by
  induction s using Quotient.inductionOn with | h l => ?_
  simp only [quot_mk_to_coe, coe_card] at hs ⊢
  subst hs
  exact ⟨fun j ↦ l[j.val], by rw [Fin.univ_val_map, List.ofFn_getElem]⟩

variable {α : Type*} [DecidableEq α] {m : Multiset α}

/-- Filtering the finite type of occurrences by a predicate on values counts the elements
of the filtered multiset with multiplicity. -/
@[simp]
theorem card_filter_univ_coe (s : Multiset α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x : s ↦ p (x : α)).card = (s.filter p).card := by
  conv_rhs => rw [← map_univ_coe s, filter_map, card_map]
  rw [Finset.card_def, Finset.filter_val]
  rfl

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
