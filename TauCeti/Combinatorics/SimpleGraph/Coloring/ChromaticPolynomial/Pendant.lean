/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Pendant
import Mathlib.Algebra.Polynomial.Roots

/-!
# The chromatic polynomial at a pendant vertex

Removing a vertex `x` whose only neighbour is `y` divides the chromatic polynomial by `X - 1`.
The identity `SimpleGraph.chromaticPolynomial_eq_sub_one_mul_of_forall_adj_eq` applies to any
finite graph with such a vertex and supplies the leaf-removal step for the tree formula.

## References

The leaf-removal argument follows B. Braams, `lean-ASGT`, file
`ASGT/GraphPolynomials/Chromatic.lean` (<https://github.com/bjbraams/lean-ASGT>), and N. Biggs,
*Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, p. 65.
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- **Removing a pendant vertex.** If `y` is the only neighbour of the vertex `x` of a graph on a
finite vertex type, then `P_G = (X - 1) * P_{G - x}`. -/
theorem chromaticPolynomial_eq_sub_one_mul_of_forall_adj_eq [Finite V] [Fintype G.edgeSet]
    [Fintype (G.induce {x}ᶜ).edgeSet] (hxy : G.Adj x y) (hy : ∀ z, G.Adj x z → z = y) :
    G.chromaticPolynomial = (X - 1) * (G.induce {x}ᶜ).chromaticPolynomial := by
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem
    (Nat.cast_injective.comp Nat.succ_injective) fun k ↦ ?_
  simp only [Set.mem_ofPred_eq, Function.comp_apply, eval_mul, eval_chromaticPolynomial]
  simp [natCard_coloring_fin_of_forall_adj_eq hxy hy]
  ring

end SimpleGraph
