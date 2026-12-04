/-
Copyright (c) 2026 Axiom Math, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.PrimeFin
import TauCeti.Data.Nat.Interval

/-!
# Prime clusters and gaps

If arbitrarily large translates of a finite set contain at least `m + 1` primes, then the gap
from the `j`-th to the `(j + m)`-th prime is at most the diameter of that set for arbitrarily
large `j` (`TauCeti.SieveMaynard.frequently_nth_prime_add_sub_le_of_frequently_prime_count`).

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
      Nat.nth Nat.Prime (j + m) - Nat.nth Nat.Prime j ≤ H.max' hH - H.min' hH := by
  refine frequently_atTop.mpr fun J ↦ ?_
  obtain ⟨n, hn, hcount⟩ := frequently_atTop.mp h (Nat.nth Nat.Prime J)
  let a := n + H.min' hH
  let b := n + H.max' hH
  have hcard : m + 1 ≤ ((Finset.Icc a b).filter Nat.Prime).card := by
    refine hcount.trans (Finset.card_le_card_of_injOn (n + ·) ?_ ?_)
    · intro t ht
      obtain ⟨htH, hprime⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.add_le_add_left (H.min'_le t htH) n, Nat.add_le_add_left (H.le_max' t htH) n⟩,
        hprime⟩
    · intro t _ u _ htu
      exact Nat.add_left_cancel htu
  let j := Nat.count Nat.Prime a
  have hJ : J ≤ j := by
    rw [← Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime J]
    exact Nat.count_monotone Nat.Prime (hn.trans (Nat.le_add_right _ _))
  have hfirst : a ≤ Nat.nth Nat.Prime j := Nat.le_nth_count Nat.infinite_setOfPred_prime a
  have hindex : j + m < Nat.count Nat.Prime (b + 1) := by
    rw [Nat.card_filter_Icc_eq_count_sub] at hcard
    dsimp only [j]
    omega
  have hlast : Nat.nth Nat.Prime (j + m) ≤ b :=
    Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hindex)
  refine ⟨j, hJ, ?_⟩
  dsimp only [a, b] at hfirst hlast
  omega

end TauCeti.SieveMaynard
