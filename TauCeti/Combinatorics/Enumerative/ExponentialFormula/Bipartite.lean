/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Enumeration

/-!
# The exponential generating function of the labelled bipartite graphs

Let `β n` be the number of two-colourable simple graphs on `n` labelled vertices, and let
`γ n = ∑ₖ (n choose k) 2 ^ (k (n - k))`, the number of graphs on `n` labelled vertices with a
chosen proper two-colouring. Then `(∑ₙ β n Xⁿ / n!)² = ∑ₙ γ n Xⁿ / n!`. The first values are
`1, 1, 2, 7, 41, 376` for `β` and `1, 2, 6, 26, 162, 1442` for `γ`.

The coefficients of the square are binomial convolutions, so this is the identity
`SimpleGraph.sum_choose_mul_natCard_colorable_two` between numbers of graphs.

## Main results

* `TauCeti.egf_natCard_colorable_two_sq`: the displayed identity, over every semiring that is a
  `ℚ`-algebra.

## References

* Herbert S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994,
  Theorem 3.11.1, (3.11.5), p. 89.
* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, Note II.27, p. 138.
-/

public section

open Finset

namespace TauCeti

/-- **Labelled bipartite graphs.** The square of the exponential generating function of the numbers
of two-colourable simple graphs on `Fin n` is the exponential generating function of
`∑ₖ (n choose k) 2 ^ (k (n - k))`. -/
theorem egf_natCard_colorable_two_sq (R : Type*) [Semiring R] [Algebra ℚ R] :
    egf (fun n ↦ (Nat.card {G : SimpleGraph (Fin n) // G.Colorable 2} : R)) ^ 2 =
      egf fun n ↦ ∑ k ∈ range (n + 1), (n.choose k : R) * 2 ^ (k * (n - k)) := by
  rw [sq, egf_mul_egf, egf_inj]
  funext n
  simp only [hurwitzMul_eq_sum_cast, mul_assoc]
  exact_mod_cast congrArg (Nat.cast (R := R)) (SimpleGraph.sum_choose_mul_natCard_colorable_two n)

end TauCeti
