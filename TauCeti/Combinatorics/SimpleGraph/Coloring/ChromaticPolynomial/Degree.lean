/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic

import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Coeff

/-!
# The leading term of the chromatic polynomial

On a finite vertex type, the chromatic polynomial `P_G` is monic of degree `Nat.card V`,
by `SimpleGraph.isMonicOfDegree_chromaticPolynomial`. The `natDegree`
statement also holds for a graph with finitely many edges on an infinite vertex type, where
`Nat.card V = 0` and `P_G` is a constant.
This constant is `0` when `G` has an edge, and `natDegree 0 = 0`.

## Main statements

* `SimpleGraph.chromaticPolynomial_monic`: on a finite vertex type, the chromatic polynomial is
  monic.
* `SimpleGraph.natDegree_chromaticPolynomial`: the chromatic polynomial of a graph with finitely
  many edges has `natDegree` equal to `Nat.card V`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge Mathematical Library, Cambridge
  University Press, 1993: Chapters 9-10, pp. 63-78. The statement is on p. 64.
-/

public section

open Finset Polynomial

namespace SimpleGraph

variable {V : Type*}

/-- On a finite vertex type, the chromatic polynomial is monic. -/
theorem chromaticPolynomial_monic [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial.Monic := by
  cases nonempty_fintype V
  exact G.isMonicOfDegree_chromaticPolynomial.monic

/-- The chromatic polynomial of a graph with finitely many edges has `natDegree` equal to
`Nat.card V`. On an infinite vertex type both sides are `0`, also when the polynomial is `0`. -/
@[simp]
theorem natDegree_chromaticPolynomial (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial.natDegree = Nat.card V := by
  cases finite_or_infinite V
  · cases nonempty_fintype V
    rw [Nat.card_eq_fintype_card, G.isMonicOfDegree_chromaticPolynomial.natDegree_eq]
  · rw [Nat.card_eq_zero_of_infinite, chromaticPolynomial_def,
      Finset.sum_congr rfl fun A _ ↦ by
        rw [numComponents_eq_zero (Finset.finite_toSet A), pow_zero, mul_one]]
    exact_mod_cast natDegree_intCast (∑ A ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ #A)

end SimpleGraph
