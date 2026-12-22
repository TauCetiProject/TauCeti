/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.WellFounded

/-!
# Injective self-maps that move every point down

In a partial order whose strict order is well founded, an injective map `f` with `f x ≤ x` for
every `x` is the identity. By well-founded induction, if `f` fixes every point below `x` and
`f x < x`, then `f` fixes `f x`, so `f (f x) = f x` and injectivity gives `f x = x`.

So when two complete families of pairwise distinct objects are indexed by a finite partial order,
and each object of the first family is isomorphic to an object of the second family with a smaller
or equal index, it is isomorphic to the object with the same index.

## Main results

* `Function.Injective.eq_id_of_le_id`: an injective self-map of a well-founded partial
  order lying below the identity is the identity.
-/

public section

namespace Function.Injective

variable {α : Type*} [PartialOrder α] [WellFoundedLT α] {f : α → α}

/-- In a well-founded partial order, an injective self-map `f` with `f ≤ id`, that is, `f x ≤ x`
for every `x`, is the identity. -/
theorem eq_id_of_le_id (hf : Injective f) (h : f ≤ id) : f = id := by
  funext x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    by_contra hx
    have hlt : f x < x := (h x).lt_of_ne hx
    exact hx (hf (ih (f x) hlt))

end Function.Injective
