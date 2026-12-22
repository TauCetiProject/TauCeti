/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.MarginalVector
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting player orders with prescribed predecessors

For a coalition `S` not containing a player `i`, exactly
`S.card! * (Fintype.card ι - 1 - S.card)!` orders have `S` as the predecessors of `i`.
This multiplicity converts uniform averages of marginal vectors into coalition sums.
It is the `Nat.card` form of `TauCeti.card_filter_predecessors_eq`, which counts the same orders
as a `Finset` filter.

The counting convention follows L. S. Shapley, *A value for n-person games*, RAND P-295
(1952), Section 6, and the coefficients in formulas (12)–(13).
See also L. S. Shapley, *Notes on n-person games VII: cores of convex games*,
RAND RM-4571-PR (1965), Section 2.3, formulas (9)–(10), for the order and marginal-vector
convention.
-/

public section

namespace Finset

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- The number of orders with a prescribed predecessor coalition. Both the order within
that coalition and the order after the player can be chosen freely. -/
theorem card_orders_predecessors (S : Finset ι) {i : ι} (hi : i ∉ S) :
    Nat.card {σ : ι ≃ Fin (Fintype.card ι) // predecessors σ i = S} =
      S.card.factorial * (Fintype.card ι - 1 - S.card).factorial := by
  classical
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using card_filter_predecessors_eq hi

end Finset
