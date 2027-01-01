/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic

/-!
# Monotonicity along the reversal of `Fin n`

Reading a tuple `f : Fin n → α` backwards swaps monotone and antitone: `f ∘ Fin.rev` is monotone
exactly when `f` is antitone, and antitone exactly when `f` is monotone.

## Main results

* `Fin.monotone_comp_rev_iff`: `Monotone (f ∘ Fin.rev) ↔ Antitone f`.
* `Fin.antitone_comp_rev_iff`: `Antitone (f ∘ Fin.rev) ↔ Monotone f`.
-/

public section

namespace Fin

variable {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}

/-- A tuple read backwards is monotone exactly when the tuple is antitone. -/
@[simp]
theorem monotone_comp_rev_iff : Monotone (f ∘ rev) ↔ Antitone f :=
  ⟨fun h _ _ hab ↦ by simpa using h (rev_le_rev.2 hab), fun h _ _ hab ↦ h (rev_le_rev.2 hab)⟩

/-- A tuple read backwards is antitone exactly when the tuple is monotone. -/
@[simp]
theorem antitone_comp_rev_iff : Antitone (f ∘ rev) ↔ Monotone f :=
  ⟨fun h _ _ hab ↦ by simpa using h (rev_le_rev.2 hab), fun h _ _ hab ↦ h (rev_le_rev.2 hab)⟩

end Fin
