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
words over `α` whose image lies in the language `C` over `β`.

## Main statements

* `Language.comap_kstar`: taking preimages commutes with the Kleene star.
-/

public section

open scoped Computability

namespace Language

variable {α β : Type*}

/-- The preimage of a language under a map `f` of alphabets: the words whose letterwise image under
`f` lies in the language. -/
def comap (f : α → β) (C : Language β) : Language α :=
  {w | w.map f ∈ C}

@[simp] theorem mem_comap {f : α → β} {C : Language β} {w : List α} :
    w ∈ C.comap f ↔ w.map f ∈ C :=
  Iff.rfl

/-- Taking preimages under a map of alphabets commutes with the Kleene star: a factorization of the
image of a word cuts the word itself. -/
@[simp] theorem comap_kstar (f : α → β) (C : Language β) : C∗.comap f = (C.comap f)∗ := by
  ext w
  rw [mem_comap]
  constructor
  · rintro ⟨L, hw, hL⟩
    induction L generalizing w with
    | nil =>
      obtain rfl : w = [] := by simpa using hw
      exact nil_mem_kstar _
    | cons b L ih =>
      rw [List.flatten_cons, List.map_eq_append_iff] at hw
      obtain ⟨u, v, rfl, rfl, hv⟩ := hw
      have hu : u ∈ (C.comap f)∗ := (le_kstar : C.comap f ≤ _) (hL _ List.mem_cons_self)
      rw [← kstar_mul_kstar]
      exact append_mem_mul hu (ih v hv fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))
  · rintro ⟨L, rfl, hL⟩
    rw [List.map_flatten]
    exact join_mem_kstar (by simpa using hL)

end Language
