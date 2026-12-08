/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Mutation

/-!
# Seeds with nonzero compatibility weights

Nonzero weights prevent zero exchange columns, so no additional admissibility
condition is needed in a division semiring. The convention for ordinary quantum
seeds is to set the compatibility weights equal to the chosen positive matrix
symmetrizer. This condition is invariant under mutation.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), Definition 3.1, Proposition 3.3 and Proposition 3.4.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
  [Fintype I] [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {s t : Seed c row u B} {k : K}

/-- A zero exchange column forces its compatibility weight to vanish. -/
theorem weights_eq_zero_of_column_eq_zero (s : Seed c row u B) (k : K)
    (h : ∀ i, s.state.exchange.matrix i k = 0) : s.weights k = 0 := by
  simp [s.weights_apply, h]

/-- If all compatibility weights are nonzero, every exchange passes the zero-column
admissibility test. -/
theorem admissible_of_weights_ne_zero (s : Seed c row u B)
    (hw : ∀ k, s.weights k ≠ 0) : s.Admissible :=
  admissible_iff.mpr fun k hk ↦ (hw k (s.weights_eq_zero_of_column_eq_zero k hk)).elim

/-- Mutation preserves and reflects equality of the weights with the chosen symmetrizer. -/
theorem IsMutation.weights_eq_symmetrizer_iff [DecidableEq K] (h : s.IsMutation k t) :
    t.weights = t.state.exchange.symmetrizer ↔ s.weights = s.state.exchange.symmetrizer := by
  simp [h.weights_eq, h.state_eq]

/-- A seed whose weights are those of its chosen symmetrizer is admissible. -/
theorem admissible_of_weights_eq_symmetrizer (s : Seed c row u B)
    (hw : s.weights = s.state.exchange.symmetrizer) : s.Admissible := by
  apply s.admissible_of_weights_ne_zero
  rw [hw]
  exact fun k ↦ (s.state.exchange.symmetrizer_pos k).ne'

end TauCeti.Seed
