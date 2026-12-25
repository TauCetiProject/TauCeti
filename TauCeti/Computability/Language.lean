/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language

/-!
# Preimages of languages under a map of alphabets

A map `f : α → β` of alphabets acts letterwise on words, and `Language.comap f C` is the set of
words over `α` whose image lies in the language `C` over `β`. Like the image `Language.map f`, it is
a homomorphism of semirings: it preserves unions and concatenations of languages.

## Main definitions

* `Language.comap`: the preimage of a language under a map of alphabets, as a ring homomorphism.

## Main statements

* `Language.comap_kstar`: taking preimages commutes with the Kleene star.
-/

public section

open scoped Computability

namespace Language

variable {α β : Type*}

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

end Language
