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
-/

public section

open Finset Polynomial

namespace SimpleGraph

variable {V α β : Type*} (G : SimpleGraph V)

/-- The proper colourings by `α ⊕ β` whose set of vertices with a colour in `α` is `S` are the
pairs of proper colourings of `G[S]` by `α` and of `G[Sᶜ]` by `β`. -/
private noncomputable def coloringSumFiberEquiv (S : Set V) :
    {C : G.Coloring (α ⊕ β) // {v | (C v).isLeft} = S} ≃
      (G.induce S).Coloring α × (G.induce Sᶜ).Coloring β := by
  classical
  have hl {C : G.Coloring (α ⊕ β)} (hC : {v | (C v).isLeft} = S) (v : S) : (C v).isLeft :=
    hC.ge v.property
  have hr {C : G.Coloring (α ⊕ β)} (hC : {v | (C v).isLeft} = S) (v : ↥Sᶜ) : (C v).isRight :=
    Sum.not_isLeft.1 fun h ↦ v.property (hC.le h)
  exact
    { toFun C :=
        (⟨fun v ↦ (C.val v).getLeft (hl C.property v), fun {v w} h he ↦
            C.val.valid h (by simpa using congrArg (Sum.inl (β := β)) he)⟩,
          ⟨fun v ↦ (C.val v).getRight (hr C.property v), fun {v w} h he ↦
            C.val.valid h (by simpa using congrArg (Sum.inr (α := α)) he)⟩)
      invFun C :=
        ⟨⟨fun v ↦ if h : v ∈ S then .inl (C.1 ⟨v, h⟩) else .inr (C.2 ⟨v, h⟩), by
            intro v w hvw
            by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
            · simpa [hv, hw] using C.1.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw
            · simp [hv, hw]
            · simp [hv, hw]
            · simpa [hv, hw] using C.2.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw⟩,
          by
            ext v
            by_cases hv : v ∈ S <;> simp [hv]⟩
      left_inv C := by
        ext v
        simp
      right_inv C := by
        ext v
        · simp
        · have hv : (v : V) ∉ S := v.property
          simp [hv] }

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
  rw [Fintype.finsetEquivSet_apply, Nat.card_congr (G.coloringSumFiberEquiv (S : Set V)),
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
