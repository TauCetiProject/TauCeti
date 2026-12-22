/-
Copyright (c) 2026 Axiom Math, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Data.Nat.Nth

/-!
# Prime clusters and gaps

If arbitrarily large translates of a finite set contain at least `m + 1` primes, then the gap
from the `j`-th to the `(j + m)`-th prime is at most the diameter of that set for arbitrarily
large `j` (`TauCeti.SieveMaynard.frequently_nth_prime_add_sub_le_of_frequently_prime_count`).

This specializes `Nat.frequently_nth_add_sub_le_of_frequently_card_filter` to the primes.
The counting proof follows Axiom Math's
[bounded-gaps endgame](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Endgame/ManyPrimes.lean)
and [translation step](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Endgame/Main.lean),
formalizing Maynard, *Small gaps between primes*, Proposition 4.2, last sentence.
-/

public section

open Filter

namespace TauCeti.SieveMaynard

/-- If at least `m + 1` elements of `n + H` are prime for arbitrarily large `n`, then the gap
from prime `j` to prime `j + m` is at most `max H - min H` for arbitrarily large `j`. Prime
indices start at zero. -/
theorem frequently_nth_prime_add_sub_le_of_frequently_prime_count {H : Finset ℕ}
    (hH : H.Nonempty) {m : ℕ}
    (h : ∃ᶠ n in atTop, m + 1 ≤ (H.filter fun t ↦ (n + t).Prime).card) :
    ∃ᶠ j in atTop,
      Nat.nth Nat.Prime (j + m) - Nat.nth Nat.Prime j ≤ H.max' hH - H.min' hH :=
  Nat.frequently_nth_add_sub_le_of_frequently_card_filter hH h

end TauCeti.SieveMaynard
