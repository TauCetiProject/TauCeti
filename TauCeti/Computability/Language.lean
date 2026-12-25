/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language

/-!
# Membership and inclusion of languages

Mathlib's `Language α` is a type synonym of `Set (List α)`, so lemmas about sets do not apply to it
directly. This file adds the membership lemmas for the language of all words and for the language of
a single word, and describes the order of languages by membership.
-/

public section

namespace Language

variable {α : Type*}

/-- Every word belongs to the largest language. -/
@[simp] theorem mem_top (x : List α) : x ∈ (⊤ : Language α) := Set.mem_univ x

/-- A word belongs to the language of a single word exactly when it is that word. -/
@[simp] theorem mem_singleton {x y : List α} : x ∈ ({y} : Language α) ↔ x = y :=
  Set.mem_singleton_iff

/-- The language containing only the empty word is `1`. -/
@[simp] theorem singleton_nil : ({[]} : Language α) = 1 := rfl

/-- A language is smaller than another exactly when each of its words belongs to the other. -/
theorem le_def {l m : Language α} : l ≤ m ↔ ∀ x ∈ l, x ∈ m := Iff.rfl

end Language
