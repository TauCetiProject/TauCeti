/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The addition formula for the chromatic polynomial

A proper colouring of a graph `G` by the disjoint union of two sets of colours splits the vertices
into the set `S` coloured from the first set and its complement, and restricts to proper colourings
of the induced subgraphs `G[S]` and `G[Sᶜ]`; any two such colourings arise from exactly one
colouring of `G`. Counting colourings gives the addition formula

`P_G(a + b) = ∑_S P_{G[S]}(a) P_{G[Sᶜ]}(b)`,

the sum over all sets `S` of vertices, first for natural numbers and then for all integers `a` and
`b`, since both sides are polynomials. It says that the chromatic polynomials of the induced
subgraphs behave like a sequence of polynomials of binomial type.

## Main statements

* `SimpleGraph.natCard_coloring_sum`: the number of proper colourings by a disjoint union of two
  sets of colours.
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

variable {V α β : Type*} (G : SimpleGraph V)

/-- The number of proper colourings of `G` by a disjoint union `α ⊕ β` of two finite sets of colours
is the sum, over the sets `S` of vertices, of the number of proper colourings of `G[S]` by `α` times
that of `G[Sᶜ]` by `β`. -/
theorem natCard_coloring_sum [Fintype V] [Finite α] [Finite β] :
    Nat.card (G.Coloring (α ⊕ β)) =
      ∑ S : Finset V, Nat.card ((G.induce (S : Set V)).Coloring α) *
        Nat.card ((G.induce (S : Set V)ᶜ).Coloring β) := by
  classical
  have : Finite (G.Coloring (α ⊕ β)) := Finite.of_injective _ DFunLike.coe_injective
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv fun C : G.Coloring (α ⊕ β) ↦
    {v | (C v).isLeft}).symm, Nat.card_sigma]
  refine (Fintype.sum_equiv Fintype.finsetEquivSet _ _ fun S ↦ ?_).symm
  rw [Fintype.finsetEquivSet_apply, Nat.card_congr (Coloring.sumFiberEquiv G (S : Set V)),
    Nat.card_prod]

/-- **The addition formula for the chromatic polynomial**:
`P_G(a + b) = ∑_S P_{G[S]}(a) P_{G[Sᶜ]}(b)` for all integers `a` and `b`, the sum over the sets `S`
of vertices. -/
theorem eval_add_chromaticPolynomial [Fintype V] [Fintype G.edgeSet]
    [∀ S : Set V, Fintype (G.induce S).edgeSet] (a b : ℤ) :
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
