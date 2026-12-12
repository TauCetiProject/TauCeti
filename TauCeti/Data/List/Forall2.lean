/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.OfFn

/-!
# Lists related entrywise, and entrywise into a sublist

The list `f 0, …, f (n - 1)` is related entrywise by `R` to a list `l` exactly when `l` is the list
`g 0, …, g (n - 1)` of a function `g` with `R (f i) (g i)` for every `i`
(`List.forall₂_ofFn_left_iff`). This turns an entrywise condition on lists into a family of
conditions indexed by `Fin n`, one for each entry.

The second part is about `List.SublistForall₂ R l₁ l₂`, the relation of Higman's lemma: `l₁` is
related entrywise by `R` to a sublist of `l₂`. Mathlib shows that it is reflexive or transitive
when `R` is, on the whole type. Here the same arguments are run with hypotheses on `R` only for
the members of the lists involved (`List.SublistForall₂.imp_of_mem`,
`List.SublistForall₂.trans_of_mem`, `List.SublistForall₂.antisymm_of_mem`). This is what an
induction on a nested inductive type needs, where the hypothesis is available only for the
entries of one list. Also, a relation into a list that is no longer than the first one is an
entrywise relation (`List.SublistForall₂.forall₂_of_length_le`).
-/

public section

namespace List

variable {α β γ : Type*} {R : α → β → Prop}

/-- `List.ofFn f` is related entrywise by `R` to a list exactly when that list is `List.ofFn g` for
a function `g` with `R (f i) (g i)` for every `i`. -/
theorem forall₂_ofFn_left_iff {n : ℕ} {f : Fin n → α} {l : List β} :
    Forall₂ R (ofFn f) l ↔ ∃ g : Fin n → β, (∀ i, R (f i) (g i)) ∧ l = ofFn g := by
  simp only [forall₂_iff_get, length_ofFn, get_ofFn]
  refine ⟨fun ⟨hn, h⟩ => ⟨fun i => l.get (Fin.cast hn i), fun ⟨i, hi⟩ => ?_, ?_⟩, ?_⟩
  · simpa only [Fin.cast_mk] using h i hi (hn ▸ hi)
  · exact (ofFn_get l).symm.trans (ofFn_congr hn.symm _)
  · rintro ⟨g, h, rfl⟩
    exact ⟨by simp, fun i h₁ _ => by simpa using h ⟨i, h₁⟩⟩

namespace SublistForall₂

variable {l₁ : List α} {l₂ : List β}

/-- A list related entrywise to a sublist of `l₂` is no longer than `l₂`. -/
theorem length_le (h : SublistForall₂ R l₁ l₂) : l₁.length ≤ l₂.length := by
  obtain ⟨l, hl, hs⟩ := sublistForall₂_iff.1 h
  exact hl.length_eq ▸ hs.length_le

/-- If `l₁` is related entrywise to a sublist of `l₂` and `l₂` is no longer than `l₁`, then the
sublist is `l₂` itself, so `l₁` and `l₂` are related entrywise. -/
theorem forall₂_of_length_le (h : SublistForall₂ R l₁ l₂) (hl : l₂.length ≤ l₁.length) :
    Forall₂ R l₁ l₂ := by
  obtain ⟨l, hl₁, hs⟩ := sublistForall₂_iff.1 h
  rwa [← hs.eq_of_length_le (hl₁.length_eq ▸ hl)]

/-- Each entry of `l₁` is related to some entry of `l₂`. -/
theorem exists_of_mem_left (h : SublistForall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) :
    ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => exact absurd ha not_mem_nil
  | cons hab _ ih =>
    rcases mem_cons.1 ha with rfl | ha
    · exact ⟨_, mem_cons_self, hab⟩
    · obtain ⟨b, hb, hab⟩ := ih ha
      exact ⟨b, mem_cons_of_mem _ hb, hab⟩
  | cons_right _ ih =>
    obtain ⟨b, hb, hab⟩ := ih ha
    exact ⟨b, mem_cons_of_mem _ hb, hab⟩

/-- `SublistForall₂` is monotone in the relation, which only needs comparing on the members of
the two lists. -/
theorem imp_of_mem {S : α → β → Prop} (H : ∀ a ∈ l₁, ∀ b ∈ l₂, R a b → S a b)
    (h : SublistForall₂ R l₁ l₂) : SublistForall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (H _ mem_cons_self _ mem_cons_self hab)
      (ih fun a ha b hb ↦ H a (mem_cons_of_mem _ ha) b (mem_cons_of_mem _ hb))
  | cons_right _ ih =>
    exact .cons_right (ih fun a ha b hb ↦ H a ha b (mem_cons_of_mem _ hb))

/-- `SublistForall₂` composes relations `R` and `S` into a relation `T` that follows from them
on the members of the three lists. With `R = S = T`, this is transitivity, given only for the
members of the lists. -/
theorem trans_of_mem {S : β → γ → Prop} {T : α → γ → Prop} {l₃ : List γ}
    (H : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, R a b → S b c → T a c)
    (h₁ : SublistForall₂ R l₁ l₂) (h₂ : SublistForall₂ S l₂ l₃) : SublistForall₂ T l₁ l₃ := by
  induction h₂ generalizing l₁ with
  | nil =>
    cases h₁
    exact .nil
  | cons hbc _ ih =>
    rcases h₁ with _ | ⟨hab, h₁⟩ | h₁
    · exact .nil
    · exact .cons (H _ mem_cons_self _ mem_cons_self _ mem_cons_self hab hbc)
        (ih (fun a ha b hb c hc ↦ H a (mem_cons_of_mem _ ha) b (mem_cons_of_mem _ hb) c
          (mem_cons_of_mem _ hc)) h₁)
    · exact .cons_right
        (ih (fun a ha b hb c hc ↦ H a ha b (mem_cons_of_mem _ hb) c (mem_cons_of_mem _ hc)) h₁)
  | cons_right _ ih =>
    exact .cons_right (ih (fun a ha b hb c hc ↦ H a ha b hb c (mem_cons_of_mem _ hc)) h₁)

/-- Two lists each related entrywise to a sublist of the other are equal, when `R` is
antisymmetric on their members. -/
theorem antisymm_of_mem {R : α → α → Prop} {l₁ l₂ : List α}
    (H : ∀ a ∈ l₁, ∀ b ∈ l₂, R a b → R b a → a = b)
    (h₁ : SublistForall₂ R l₁ l₂) (h₂ : SublistForall₂ R l₂ l₁) : l₁ = l₂ := by
  replace h₂ := h₂.forall₂_of_length_le h₁.length_le
  replace h₁ := h₁.forall₂_of_length_le h₂.length_eq.le
  induction h₁ with
  | nil => rfl
  | cons hab _ ih =>
    obtain _ | ⟨hba, h₂⟩ := h₂
    rw [H _ mem_cons_self _ mem_cons_self hab hba,
      ih (fun a ha b hb ↦ H a (mem_cons_of_mem _ ha) b (mem_cons_of_mem _ hb)) h₂]

end SublistForall₂

end List
