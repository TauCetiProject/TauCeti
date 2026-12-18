/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.RtPolynomial
public import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.GroupTheory.Perm.LongestElement

/-!
# Tilde-R polynomials in the symmetric group

The full Bruhat interval on three letters gives a tilde-R polynomial with two terms.
`TauCeti.rtPolynomial_one_revPerm_three` specializes the reduced word calculation
`CoxeterSystem.rtPolynomial_one_simple_mul_simple_mul_simple` to the adjacent transpositions
of `TauCeti.permCoxeterSystem`. The length formula
`TauCeti.permCoxeterSystem_length_revPerm` verifies that the word for `Fin.revPerm` is reduced.

The normalization is that of A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*,
Springer GTM 231 (2005), Propositions 5.3.1–5.3.2.
-/

public section

open Polynomial

namespace TauCeti

/-- In the symmetric group on three letters, the tilde-R polynomial from the identity
to the reverse permutation is `q³ + q`. -/
@[simp↓] theorem rtPolynomial_one_revPerm_three :
    (permCoxeterSystem 3).rtPolynomial 1 Fin.revPerm = X ^ 3 + X := by
  have hw : (permCoxeterSystem 3).simple 0 * (permCoxeterSystem 3).simple 1 *
      (permCoxeterSystem 3).simple 0 = Fin.revPerm := by
    simp only [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]
    decide
  rw [← hw]
  apply CoxeterSystem.rtPolynomial_one_simple_mul_simple_mul_simple
  rw [hw, permCoxeterSystem_length_revPerm]
  decide

end TauCeti
