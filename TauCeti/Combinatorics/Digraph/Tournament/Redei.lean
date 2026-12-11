/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Basic
import TauCeti.Combinatorics.Digraph.Hamiltonian.Enumeration
import TauCeti.Combinatorics.Digraph.Tournament.CycleSum
import Mathlib.Data.ZMod.Basic

/-!
# Rédei's parity theorem

Every finite tournament has an odd number of spanning paths, including the empty tournament.
The nontrivial case identifies the path count modulo two with the rooted single-cycle sum of
the dominance matrix. That sum is one by the complementary principal-minor identity.

## References

* J. W. Moon, *Topics on Tournaments*, 1968, Theorem 14 and its proof, pp. 28–31.
-/

public section

namespace Digraph.IsTournament

variable {V : Type*} {T : Digraph V}

/-- **Rédei's parity theorem.** Every finite tournament has an odd number of spanning paths.
The empty tournament has the unique spanning path `[]`. -/
theorem odd_card_isSpanningPath [Finite V] (hT : T.IsTournament) :
    Odd (Nat.card {l : List V // T.IsSpanningPath l}) := by
  classical
  let := Fintype.ofFinite V
  cases subsingleton_or_nontrivial V with
  | inr h =>
    exact ZMod.natCast_eq_one_iff_odd.mp
      ((T.natCast_card_isSpanningPath_eq_sum (R := ZMod 2)).trans
        hT.sum_sum_isCycleOn_univ_prod_updateCol_eq_one)
  | inl _ =>
    rw [T.card_isSpanningPath_of_subsingleton]
    decide

end Digraph.IsTournament
