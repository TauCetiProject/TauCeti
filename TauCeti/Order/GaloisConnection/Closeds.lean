/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Closure

/-!
# Closed elements of the closure operator of a Galois insertion

Mathlib's `ClosureOperator.gi` is the Galois insertion of the closed elements of a closure operator.
This file proves the converse: every Galois insertion `l ⊣ u` between partial orders is of this
form, with `c = u ∘ l`.

## Main definitions

* `GaloisInsertion.orderIsoCloseds`: the order isomorphism `b ↦ u b` onto the closed elements of a
  closure operator `c` with `c a = u (l a)`. Its inverse is `a ↦ l a`.
-/

public section

namespace GaloisInsertion

variable {α β : Type*} [PartialOrder α] [PartialOrder β] {l : α → β} {u : β → α}

/-- For a Galois insertion `l ⊣ u` and a closure operator `c` with `c a = u (l a)`, the map `u` is
an order isomorphism onto the closed elements of `c`, with inverse `l`. The operator `c` is an
argument, so that it can be given in a form with a simpler membership condition than
`GaloisConnection.closureOperator`. -/
def orderIsoCloseds (gi : GaloisInsertion l u) (c : ClosureOperator α) (hc : ∀ a, c a = u (l a)) :
    β ≃o c.Closeds where
  toFun b := ⟨u b, c.isClosed_iff.2 ((hc _).trans (gi.gc.u_l_u_eq_u b))⟩
  invFun a := l a
  left_inv b := gi.l_u_eq b
  right_inv a := Subtype.ext ((hc a).symm.trans a.property.closure_eq)
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk]
    rw [← gi.gc, gi.l_u_eq]

/-- The closed element that corresponds to `b` is `u b`. -/
@[simp]
theorem coe_orderIsoCloseds_apply (gi : GaloisInsertion l u) (c : ClosureOperator α)
    (hc : ∀ a, c a = u (l a)) (b : β) : (gi.orderIsoCloseds c hc b : α) = u b :=
  (rfl)

/-- The element that corresponds to a closed element `a` is `l a`. -/
@[simp]
theorem orderIsoCloseds_symm_apply (gi : GaloisInsertion l u) (c : ClosureOperator α)
    (hc : ∀ a, c a = u (l a)) (a : c.Closeds) : (gi.orderIsoCloseds c hc).symm a = l a :=
  (rfl)

end GaloisInsertion
