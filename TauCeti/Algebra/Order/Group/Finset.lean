/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Addition distributes over finite suprema and infima

In `WithBot α`, for a linearly ordered `α` with monotone addition, adding an element `a` is a
monotone map sending `⊥` to `⊥`, so it commutes with `Finset.sup`, the supremum of the empty family
being `⊥` on both sides. This is the distributivity of the max-plus product over the max-plus sum,
used to compute products of max-plus matrices.

Mathlib's `Finset.sup_add` and `Finset.add_sup` state the same distributivity in a canonically
ordered additive monoid and for nonempty finite sets, and Mathlib's `Finset.sup'_mul` and
`Finset.sup'_add` state it for nonempty finite suprema in a linearly ordered group. The infimum
versions `Finset.inf'_mul` and `Finset.inf'_add` are proved here, for any linear order in which
multiplication (addition) on the right is monotone.

## Main results

* `WithBot.finset_sup_add`: `s.sup f + a = s.sup fun i ↦ f i + a`.
* `WithBot.add_finset_sup`: `a + s.sup f = s.sup fun i ↦ a + f i`.
* `Finset.inf'_add`: `s.inf' hs f + a = s.inf' hs fun i ↦ f i + a`.
-/

public section

namespace Finset

variable {ι M : Type*} [Mul M] [LinearOrder M]

/-- Multiplying on the right by a constant distributes over a nonempty finite infimum, when right
multiplication is monotone. -/
@[to_additive /-- Adding a constant on the right distributes over a nonempty finite infimum, when
right addition is monotone. -/]
theorem inf'_mul [MulRightMono M] (s : Finset ι) (f : ι → M) (a : M) (hs : s.Nonempty) :
    s.inf' hs f * a = s.inf' hs fun i ↦ f i * a :=
  apply_inf'_eq_inf'_comp hs (· * a) fun _ _ ↦ min_mul _ _ a

end Finset

namespace WithBot

variable {ι α : Type*} [Add α] [LinearOrder α]

/-- Adding an element on the right distributes over a finite supremum in `WithBot α`. -/
theorem finset_sup_add [AddRightMono α] (s : Finset ι) (f : ι → WithBot α) (a : WithBot α) :
    s.sup f + a = s.sup fun i ↦ f i + a :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (· + a) (fun _ _ h ↦ add_le_add_left h a)
    (bot_add a)

/-- Adding an element on the left distributes over a finite supremum in `WithBot α`. -/
theorem add_finset_sup [AddLeftMono α] (s : Finset ι) (f : ι → WithBot α) (a : WithBot α) :
    a + s.sup f = s.sup fun i ↦ a + f i :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (a + ·) (fun _ _ h ↦ add_le_add_right h a)
    (add_bot a)

end WithBot
