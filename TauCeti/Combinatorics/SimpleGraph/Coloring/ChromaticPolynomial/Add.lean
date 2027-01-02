/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The addition formula for the chromatic polynomial

A proper colouring of a graph `G` by the disjoint union of two sets of colours splits the vertices
into the set `S` coloured from the first set and its complement, and restricts to proper colourings
of the induced subgraphs `G[S]` and `G[Sᶜ]`; any two such colourings arise from exactly one
colouring of `G`. Counting colourings (`SimpleGraph.natCard_coloring_sum`) gives the addition
formula

`P_G(a + b) = ∑_S P_{G[S]}(a) P_{G[Sᶜ]}(b)`,

the sum over all sets `S` of vertices, first for natural numbers and then for all integers `a` and
`b`, since both sides are polynomials. It says that the chromatic polynomials of the induced
subgraphs behave like a sequence of polynomials of binomial type.

## Main statements

* `SimpleGraph.eval_add_chromaticPolynomial`: the addition formula.

## References

* W. T. Tutte, *On dichromatic polynomials*, J. Combin. Theory 2 (1967), 301–320.
* B. Lass, *Le polynôme chromatique*, appendix (2006) to the electronic edition of P. Cartier and
  D. Foata, *Problèmes combinatoires de commutation et réarrangements*, Lecture Notes in Math. 85,
  Springer, 1969. Its second identity writes the generating function of the values `P_{G[S]}(k)`, in
  the algebra of set functions, as the `k`-th power of that of the independent sets; the addition
  formula is the rule for multiplying two such powers.
-/

public section

open Finset Polynomial

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **The addition formula for the chromatic polynomial**:
`P_G(a + b) = ∑_S P_{G[S]}(a) P_{G[Sᶜ]}(b)` for all integers `a` and `b`, the sum over the sets `S`
of vertices. -/
theorem eval_add_chromaticPolynomial [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] (a b : ℤ) :
    G.chromaticPolynomial.eval (a + b) =
      ∑ S : Finset V, (G.induce (S : Set V)).chromaticPolynomial.eval a *
        (G.induce (S : Set V)ᶜ).chromaticPolynomial.eval b := by
  have hinf : (Set.range ((↑) : ℕ → ℤ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  -- For natural numbers both sides count colourings.
  have hnat (m n : ℕ) : G.chromaticPolynomial.eval ((m : ℤ) + n) =
      ∑ S : Finset V, (G.induce (S : Set V)).chromaticPolynomial.eval (m : ℤ) *
        (G.induce (S : Set V)ᶜ).chromaticPolynomial.eval (n : ℤ) := by
    rw [← Nat.cast_add, eval_chromaticPolynomial,
      ← Nat.card_congr (G.recolorOfEquiv finSumFinEquiv), natCard_coloring_sum]
    simp only [eval_chromaticPolynomial, Nat.cast_sum, Nat.cast_mul]
  -- Both sides are polynomials in each variable.
  have hleft (n : ℕ) (a : ℤ) : G.chromaticPolynomial.eval (a + n) =
      ∑ S : Finset V, (G.induce (S : Set V)).chromaticPolynomial.eval a *
        (G.induce (S : Set V)ᶜ).chromaticPolynomial.eval (n : ℤ) := by
    have h := eq_of_infinite_eval_eq (G.chromaticPolynomial.comp (X + C (n : ℤ)))
      (∑ S : Finset V, (G.induce (S : Set V)).chromaticPolynomial *
        C ((G.induce (S : Set V)ᶜ).chromaticPolynomial.eval (n : ℤ))) (hinf.mono ?_)
    · simpa [eval_finsetSum] using congrArg (eval a) h
    · rintro _ ⟨m, rfl⟩
      simpa [eval_finsetSum] using hnat m n
  have h := eq_of_infinite_eval_eq (G.chromaticPolynomial.comp (C a + X))
    (∑ S : Finset V, C ((G.induce (S : Set V)).chromaticPolynomial.eval a) *
      (G.induce (S : Set V)ᶜ).chromaticPolynomial) (hinf.mono ?_)
  · simpa [eval_finsetSum] using congrArg (eval b) h
  · rintro _ ⟨n, rfl⟩
    simpa [eval_finsetSum] using hleft n a

end SimpleGraph
