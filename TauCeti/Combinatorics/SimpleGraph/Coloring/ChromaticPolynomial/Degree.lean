/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic

import Mathlib.Algebra.Polynomial.Monic

/-!
# The leading term of the chromatic polynomial

On a finite vertex type, the chromatic polynomial `P_G` is monic of degree `Nat.card V`. In
Whitney's sum `P_G = ∑_{A ⊆ E(G)} (-1)^|A| X^c(A)`, the term of `A = ∅` is `X ^ Nat.card V`, and
every nonempty set `A` of edges gives fewer than `Nat.card V` components. The `natDegree`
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

/-- On a finite vertex type, the chromatic polynomial is `X ^ Nat.card V` plus a polynomial of
smaller degree. -/
private lemma exists_chromaticPolynomial_eq_X_pow_add [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ p : ℤ[X], p.degree < Nat.card V ∧ G.chromaticPolynomial = X ^ Nat.card V + p := by
  classical
  refine ⟨∑ A ∈ G.edgeFinset.powerset.erase ∅,
    (-1) ^ #A * X ^ numComponents (A : Set (Sym2 V)), ?_, ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
    intro A hA
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.1 hA
    obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.1 hne
    have hlt := numComponents_lt_natCard (Finset.mem_coe.2 he)
      (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.1 (Finset.mem_powerset.1 hsub he)))
    have hdeg := degree_C_mul_X_pow_le (numComponents (A : Set (Sym2 V))) ((-1 : ℤ) ^ #A)
    simp only [C_pow, C_neg, C_1] at hdeg
    exact hdeg.trans_lt (by exact_mod_cast hlt)
  · rw [chromaticPolynomial_def, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp [numComponents_empty]

/-- On a finite vertex type, the chromatic polynomial is monic. -/
theorem chromaticPolynomial_monic [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial.Monic := by
  obtain ⟨p, hp, h⟩ := G.exists_chromaticPolynomial_eq_X_pow_add
  exact h ▸ monic_X_pow_add hp

/-- The chromatic polynomial of a graph with finitely many edges has `natDegree` equal to
`Nat.card V`. On an infinite vertex type both sides are `0`, also when the polynomial is `0`. -/
@[simp]
theorem natDegree_chromaticPolynomial (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial.natDegree = Nat.card V := by
  cases finite_or_infinite V
  · obtain ⟨p, hp, h⟩ := G.exists_chromaticPolynomial_eq_X_pow_add
    rw [h, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · rw [Nat.card_eq_zero_of_infinite, chromaticPolynomial_def,
      Finset.sum_congr rfl fun A _ ↦ by
        rw [numComponents_eq_zero (Finset.finite_toSet A), pow_zero, mul_one]]
    exact_mod_cast natDegree_intCast (∑ A ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ #A)

end SimpleGraph
