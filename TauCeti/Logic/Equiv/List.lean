/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD

/-!
# Codes of lists

The code of a list over an encodable type depends only on the codes of its entries: it is the
code of the list of natural numbers obtained by encoding each entry, so mapping the entries along
a function that preserves their codes preserves the code of the list. Conversely, reading the code
of a list as a list of natural numbers returns the codes of its entries. If decoding along a map
`f` of the entries is decoding in the target and keeping the elements that pass a test `p`, then
decoding lists along `List.map f` is decoding lists in the target and keeping those all of whose
entries pass `p` (`Encodable.map_listMap_decode`). For a denumerable inhabited type, finite-domain
choice can be encoded as a single natural number decoded as a list
(`Denumerable.exists_forall_lt_getI_ofNat_list_iff`).
-/

public section

namespace Encodable

variable {α : Type*} [Encodable α]

/-- The code of a list is the code of the list of the codes of its entries. -/
@[simp]
theorem encode_list_map_encode (l : List α) : encode (l.map encode) = encode l := by
  induction l <;> simp [*]

/-- Mapping the entries of a list along a function that preserves their codes preserves the code
of the list. -/
theorem encode_list_map {β : Type*} [Encodable β] {f : α → β} {l : List α}
    (hf : ∀ a ∈ l, encode (f a) = encode a) : encode (l.map f) = encode l := by
  rw [← encode_list_map_encode (l.map f), List.map_map, ← encode_list_map_encode l]
  exact congrArg encode (List.map_congr_left hf)

/-- Decoding lists along an embedding of the entries: if decoding along `f` keeps exactly the
elements passing `p`, decoding lists along `List.map f` keeps exactly the lists all of whose
entries pass `p`. -/
theorem map_listMap_decode {β : Type*} [Encodable β] {f : α → β} {p : β → Bool}
    (h : ∀ n, (decode n).map f = (decode n).filter p) (n : ℕ) :
    (decode (α := List α) n).map (List.map f) =
      (decode (α := List β) n).filter fun l => l.all p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [Option.filter]
    | succ v =>
      have ih2 := ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le v))
      have h1 := h v.unpair.1
      clear ih
      simp only [decode_list_succ]
      revert h1 ih2
      rcases decode (α := α) v.unpair.1 with _ | a <;>
        rcases decode (α := List α) v.unpair.2 with _ | l <;>
        rcases decode (α := β) v.unpair.1 with _ | b <;>
        rcases decode (α := List β) v.unpair.2 with _ | l' <;>
        simp +contextual [Option.filter, Seq.seq]

/-- A list of natural numbers is the list of codes of a list of elements of `α` exactly when
every entry decodes canonically in `α`. -/
theorem exists_map_encode_eq_iff (ls : List ℕ) :
    (∃ l : List α, l.map encode = ls) ↔ ∀ x ∈ ls, (decode (α := α) x).map encode = some x := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
    constructor
    · rintro ⟨l, hl⟩
      rcases l with _ | ⟨a, l⟩
      · simp at hl
      simp only [List.map_cons, List.cons.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · exact ih.1 ⟨l, rfl⟩ y hy
    · intro h
      have hx := h x (by simp)
      cases hd : decode (α := α) x with
      | none => simp [hd] at hx
      | some a =>
        simp only [hd, Option.map_some, Option.some.injEq] at hx
        obtain ⟨l, hl⟩ := ih.2 fun y hy => h y (by simp [hy])
        exact ⟨a :: l, by simp [hx, hl]⟩

end Encodable

namespace Denumerable

/-- Reading the code of a list as a list of natural numbers gives the codes of its entries. -/
@[simp]
theorem ofNat_encode_list {α : Type*} [Encodable α] (l : List α) :
    ofNat (List ℕ) (Encodable.encode l) = l.map Encodable.encode := by
  rw [← Encodable.encode_list_map_encode, ofNat_encode]

/-- Finite-domain choice via list coding: a family of witnesses for `y < b` in a denumerable
inhabited type can be encoded as a single natural number whose decoded list supplies each witness
at index `y`. -/
theorem exists_forall_lt_getI_ofNat_list_iff {α : Type*} [Denumerable α] [Inhabited α]
    {b : ℕ} {P : ℕ → α → Prop} :
    (∃ w : ℕ, ∀ y < b, P y ((ofNat (List α) w).getI y)) ↔ ∀ y < b, ∃ a : α, P y a := by
  refine ⟨fun ⟨w, hw⟩ y hy => ⟨(ofNat (List α) w).getI y, hw y hy⟩, fun hP => ?_⟩
  choose! f hf using hP
  refine ⟨Encodable.encode ((List.range b).map f), fun y hy => ?_⟩
  have hget : (ofNat (List α) (Encodable.encode ((List.range b).map f))).getI y = f y := by
    rw [ofNat_encode, List.getI_eq_getElem _ (by simp [hy])]
    simp
  rw [hget]
  exact hf y hy

end Denumerable
