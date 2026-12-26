/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.OfFn

/-!
# Lists of a given length as tuples

A list of length `n` is the list of the entries of a tuple indexed by `Fin n`
(`List.exists_ofFn_eq`). Mathlib's `List.ofFn_get` is the case `n = l.length`; here `n` is any
number that is equal to the length.
-/

public section

namespace List

/-- A list of length `n` is the list of the values of a function on `Fin n`. -/
theorem exists_ofFn_eq {α : Type*} {n : ℕ} {l : List α} (hl : l.length = n) :
    ∃ s : Fin n → α, ofFn s = l := by
  subst hl
  exact ⟨l.get, ofFn_get l⟩

end List
