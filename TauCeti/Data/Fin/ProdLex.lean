/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# The lexicographic order on `Fin a × Fin b`

The equivalence `finProdFinEquiv : Fin a × Fin b ≃ Fin (a * b)`, which sends `(u, v)` to
`v + b * u`, is strictly monotone for the lexicographic order on `Fin a × Fin b`.

## Main statements

* `TauCeti.strictMono_finProdFinEquiv_ofLex`: `p ↦ finProdFinEquiv (ofLex p)` is strictly
  monotone on `Fin a ×ₗ Fin b`.
-/

public section

namespace TauCeti

/-- The equivalence `finProdFinEquiv`, which sends `(u, v)` to `v + b * u`, is strictly monotone
for the lexicographic order on `Fin a × Fin b`. -/
theorem strictMono_finProdFinEquiv_ofLex {a b : ℕ} :
    StrictMono fun p : Fin a ×ₗ Fin b ↦ finProdFinEquiv (ofLex p) := by
  intro p q hpq
  obtain ⟨⟨u, v⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨u', v'⟩, rfl⟩ := toLex.surjective q
  rw [Prod.Lex.toLex_lt_toLex] at hpq
  simp only [ofLex_toLex, Fin.lt_def, finProdFinEquiv_apply_val]
  rcases hpq with h | ⟨rfl, h⟩
  · have hv : v.val < b := v.isLt
    have hu : u.val + 1 ≤ u'.val := h
    nlinarith
  · exact Nat.add_lt_add_right h _

end TauCeti
