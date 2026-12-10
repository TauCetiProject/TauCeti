/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic

/-!
# Cyclic factors of a word

The cyclic factor of length `m` of a word `w : Fin N → α` at position `i` reads `m` letters of
`w` from position `i` on, wrapping around the end of `w`. Its length `m` may exceed `N`, in which
case letters repeat. A word whose cyclic factors of length `m` are all the words of length `m`,
each once, is a de Bruijn sequence.
-/

public section

namespace TauCeti

variable {α : Type*}

/-- The cyclic factor of length `m` of the word `w` at position `i`: its `j`th letter is the
letter of `w` at position `i + j` modulo the length of `w`. -/
def cyclicFactor {N : ℕ} (w : Fin N → α) (m : ℕ) (i : Fin N) : Fin m → α :=
  fun j ↦ w ⟨(i + j) % N, Nat.mod_lt _ i.pos⟩

@[simp]
theorem cyclicFactor_apply {N : ℕ} (w : Fin N → α) (m : ℕ) (i : Fin N) (j : Fin m) :
    cyclicFactor w m i j = w ⟨(i + j) % N, Nat.mod_lt _ i.pos⟩ :=
  (rfl)

end TauCeti
