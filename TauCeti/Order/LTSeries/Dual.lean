/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelSeries

/-!
# The dual of a strictly increasing chain

Read backwards, a chain `a₀ < a₁ < ⋯ < a_n` in a preorder `α` is a strictly increasing chain in the
order dual `αᵒᵈ`. Mathlib's `RelSeries.reverse` gives the reversed series for the inverse relation;
`LTSeries.dual` is the same series as a strictly increasing chain in `αᵒᵈ`.

## Main definitions

* `LTSeries.dual`: the chain in `αᵒᵈ` with the terms in the opposite order.
* `LTSeries.dualEquiv`: reading backwards, as an equivalence of chains.
-/

public section

open OrderDual

namespace LTSeries

variable {α : Type*} [Preorder α]

/-- The chain `p` read backwards, as a strictly increasing chain in the order dual. -/
-- Exposed so that `p.dual.length` reduces to `p.length` in the types of indices.
@[expose, simps! length]
def dual (p : LTSeries α) : LTSeries αᵒᵈ :=
  p.reverse.map ⟨toDual, fun h ↦ toDual_lt_toDual.2 (SetRel.mem_inv.1 h)⟩

/-- The term `i` of the dual chain is the term `i.rev` of the chain. -/
@[simp]
theorem dual_apply (p : LTSeries α) (i : Fin (p.length + 1)) : p.dual i = toDual (p i.rev) :=
  (rfl)

/-- The dual chain starts at the last term of the chain. -/
@[simp]
theorem head_dual (p : LTSeries α) : p.dual.head = toDual p.last := by
  rw [dual, RelSeries.head_map, RelSeries.head_reverse]
  -- The relation homomorphism in `dual` is `toDual` on terms.
  rfl

/-- The dual chain ends at the head of the chain. -/
@[simp]
theorem last_dual (p : LTSeries α) : p.dual.last = toDual p.head := by
  rw [dual, RelSeries.last_map, RelSeries.last_reverse]
  -- The relation homomorphism in `dual` is `toDual` on terms.
  rfl

/-- Reading a chain backwards twice gives the chain. -/
@[simp]
theorem dual_dual (p : LTSeries α) : p.dual.dual = p :=
  -- `αᵒᵈᵒᵈ` is `α` by definition, and the term `i` of the double dual is the term `i.rev.rev`.
  RelSeries.ext rfl (funext fun i ↦ congrArg p (Fin.rev_rev i))

/-- Reading backwards, as an equivalence between the strictly increasing chains in `α` and in the
order dual. -/
def dualEquiv : LTSeries α ≃ LTSeries αᵒᵈ where
  toFun := dual
  invFun q := q.dual
  left_inv := dual_dual
  right_inv := dual_dual

/-- The forward map of `dualEquiv` is `dual`. -/
@[simp]
theorem dualEquiv_apply (p : LTSeries α) : dualEquiv p = p.dual :=
  (rfl)

/-- The inverse of `dualEquiv` reads a chain in the order dual backwards. -/
@[simp]
theorem dualEquiv_symm_apply (q : LTSeries αᵒᵈ) : dualEquiv.symm q = q.dual :=
  (rfl)

end LTSeries
