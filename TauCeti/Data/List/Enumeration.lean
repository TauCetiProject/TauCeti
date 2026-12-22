/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Equiv.Basic

/-!
# Enumerating an increasing union of finite lists

An increasing sequence of duplicate-free lists, of unbounded length and covering a type,
determines an enumeration of that type. The enumeration preserves the order of every list.
This permits constructing rearrangements by successively appending finite blocks.
-/

public section

open List

namespace TauCeti.List

/-- Nested duplicate-free lists of unbounded length covering a type extend to a bijective
enumeration, preserving every entry of every list. -/
theorem exists_equiv_of_prefix {α : Type*} (l : ℕ → List α)
    (hp : ∀ n, l n <+: l (n + 1)) (hn : ∀ n, (l n).Nodup)
    (hl : ∀ k, ∃ n, k < (l n).length) (hc : ∀ a, ∃ n, a ∈ l n) :
    ∃ e : ℕ ≃ α, ∀ n i (hi : i < (l n).length), e i = (l n)[i] := by
  classical
  have hp' (n m : ℕ) (h : n ≤ m) : l n <+: l m := by
    induction h with
    | refl => exact prefix_rfl
    | step _ ih => exact ih.trans (hp _)
  choose N hN using hl
  let f (i : ℕ) : α := (l (N i))[i]'(hN i)
  have hf (n i : ℕ) (hi : i < (l n).length) : f i = (l n)[i] := by
    have h₁ := hp' (N i) (max (N i) n) (le_max_left _ _)
    have h₂ := hp' n (max (N i) n) (le_max_right _ _)
    exact (h₁.getElem (hN i)).trans (h₂.getElem hi).symm
  have hinj : Function.Injective f := by
    intro i j hij
    let m := max (N i) (N j)
    have hi : i < (l m).length := (hN i).trans_le (hp' _ _ (le_max_left _ _)).length_le
    have hj : j < (l m).length := (hN j).trans_le (hp' _ _ (le_max_right _ _)).length_le
    rw [hf m i hi, hf m j hj] at hij
    exact (hn m).getElem_inj_iff.mp hij
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨n, ha⟩ := hc a
    obtain ⟨i, hi, hia⟩ := mem_iff_getElem.1 ha
    exact ⟨i, (hf n i hi).trans hia⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

end TauCeti.List
