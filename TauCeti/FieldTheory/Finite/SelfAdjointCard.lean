/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Congruence modulo 4 for the self-adjoint subfield of a finite field

In a field `k` with a nontrivial ring involution (`star a ≠ a`), `TauCeti.selfAdjointProdEquiv`
identifies `selfAdjoint k × selfAdjoint k ≃ k`, so `TauCeti.natCard_selfAdjoint_sq` determines the
cardinality of the fixed subfield from that of `k`: `Nat.card (selfAdjoint k) ^ 2 = Nat.card k`.
When the involution moves a square root `i` of `-1`, `TauCeti.not_isSquare_neg_one_selfAdjoint`
shows that `-1` is not a square in `selfAdjoint k`; for a finite field `k`, Mathlib's
`FiniteField.isSquare_neg_one_iff` turns this non-squareness into the congruence
`Nat.card (selfAdjoint k) % 4 = 3` (`TauCeti.FiniteField.natCard_selfAdjoint_mod_four_eq_three`).

## Main results

* `TauCeti.FiniteField.natCard_selfAdjoint_mod_four_eq_three`: when a finite field `k` has a ring
  involution moving a square root of `-1`, `Nat.card (selfAdjoint k) % 4 = 3`.

## Provenance

Adapted from `New.card_selfAdjoint` in `grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), paired with the general-field bijection
and non-square results in `TauCeti.Algebra.Star.SelfAdjoint`.
-/

public section

namespace TauCeti.FiniteField

/-- If a finite field `k` has a ring involution moving a square root `i` of `-1`, then the number
of self-adjoint elements is congruent to `3` modulo `4`. -/
theorem natCard_selfAdjoint_mod_four_eq_three {k : Type*} [Field k] [StarRing k] [Finite k]
    {i : k} (hi_sq : i * i = -1) (hi_moved : star i ≠ i) :
    Nat.card (selfAdjoint k) % 4 = 3 := by
  cases nonempty_fintype (selfAdjoint k)
  have h := not_isSquare_neg_one_selfAdjoint hi_sq hi_moved
  rwa [_root_.FiniteField.isSquare_neg_one_iff, not_not, Fintype.card_eq_nat_card] at h

end TauCeti.FiniteField
