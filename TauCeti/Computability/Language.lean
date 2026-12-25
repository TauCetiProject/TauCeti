/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language

/-!
# Membership, inclusion and preimages of languages

Mathlib's `Language α` is a type synonym of `Set (List α)`, so lemmas about sets do not apply to it
directly. This file adds the membership lemmas for the language of all words and for the language of
a single word, and describes the order of languages by membership.

A map `f : α → β` of alphabets acts letterwise on words, and `Language.comap f C` is the set of
words over `α` whose image lies in the language `C` over `β`. Like the image `Language.map f`, it is
a homomorphism of semirings: it preserves unions and concatenations of languages.

## Main definitions

* `Language.comap`: the preimage of a language under a map of alphabets, as a ring homomorphism.

## Main statements

* `Language.comap_id`, `Language.comap_comap`: functoriality of `Language.comap`.
* `Language.map_le_iff_le_comap`: `Language.map f` is left adjoint to `Language.comap f`.
* `Language.comap_kstar`: taking preimages commutes with the Kleene star.
* `Language.map_comap`: the image of a preimage is the language cut down to the words whose
  letters lie in the range of the map.
-/

public section

namespace Language

variable {α β γ : Type*}

/-- Every word belongs to the largest language. -/
@[simp] theorem mem_top (x : List α) : x ∈ (⊤ : Language α) := Set.mem_univ x

/-- A word belongs to the language of a single word exactly when it is that word. -/
@[simp] theorem mem_singleton {x y : List α} : x ∈ ({y} : Language α) ↔ x = y :=
  Set.mem_singleton_iff

/-- The language containing only the empty word is `1`. -/
@[simp] theorem singleton_nil : ({[]} : Language α) = 1 := rfl

/-- A language is smaller than another exactly when each of its words belongs to the other. -/
theorem le_def {l m : Language α} : l ≤ m ↔ ∀ x ∈ l, x ∈ m := Iff.rfl

open scoped Computability

/-- The preimage of a language under a map `f` of alphabets: the words whose letterwise image under
`f` lies in the language. It is a homomorphism of semirings, since the letterwise image of a word
is empty only for the empty word, and a factorization of the image cuts the word itself. -/
def comap (f : α → β) : Language β →+* Language α where
  toFun C := {w | w.map f ∈ C}
  map_zero' := rfl
  map_one' := Set.ext fun _ ↦ List.map_eq_nil_iff
  map_add' _ _ := rfl
  map_mul' C D := by
    ext w
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 huv.symm
      exact append_mem_mul hu hv
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨_, hu, _, hv, List.map_append.symm⟩

@[simp] theorem mem_comap {f : α → β} {C : Language β} {w : List α} :
    w ∈ comap f C ↔ w.map f ∈ C :=
  Iff.rfl

/-- Taking preimages under a map of alphabets commutes with the Kleene star. -/
@[simp] theorem comap_kstar (f : α → β) (C : Language β) : comap f C∗ = (comap f C)∗ := by
  ext w
  simp only [kstar_eq_iSup_pow, ← map_pow, mem_comap, mem_iSup]

/-- The preimage under the identity is the language itself. -/
@[simp] theorem comap_id (l : Language α) : comap id l = l := by
  ext w; simp

/-- Preimages compose: the preimage under `f` of the preimage under `g` is the preimage under
`g ∘ f`. -/
@[simp] theorem comap_comap (f : α → β) (g : β → γ) (l : Language γ) :
    comap f (comap g l) = comap (g ∘ f) l := by
  ext w; simp

/-- The image under `f` is contained in `m` exactly when `l` is contained in the preimage of `m`:
`Language.map f` is left adjoint to `Language.comap f`. -/
theorem map_le_iff_le_comap {f : α → β} {l : Language α} {m : Language β} :
    map f l ≤ m ↔ l ≤ comap f m :=
  Set.image_subset_iff

/-- The image of the preimage of `l` under `f` is the set of words of `l` all of whose letters lie
in the range of `f`. -/
theorem map_comap (f : α → β) (l : Language β) :
    map f (comap f l) = l ⊓ {w | ∀ a ∈ w, a ∈ Set.range f} := by
  have hlift :
      ∀ w : List β, (∀ a ∈ w, a ∈ Set.range f) → ∃ v : List α, v.map f = w := by
    intro w
    induction w with
    | nil => exact fun _ ↦ ⟨[], rfl⟩
    | cons a w ih =>
      intro h
      obtain ⟨b, rfl⟩ := h a (by simp)
      obtain ⟨v, hv⟩ := ih fun x hx ↦ h x (by simp [hx])
      exact ⟨b :: v, by simp [hv]⟩
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨hv, fun a ha ↦ ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨b, rfl⟩
  · rintro ⟨hw, hr⟩
    obtain ⟨v, rfl⟩ := hlift w hr
    exact ⟨v, hw, rfl⟩

end Language
