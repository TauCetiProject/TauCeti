/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Frobenius norms of commutators with diagonal matrices

The Frobenius norm of the commutator `⁅diagonal d, A⁆` is monotone in the norms of the entries
of `A`. So a matrix with some of its entries replaced by `0` has no larger commutator with a
diagonal matrix.

## Main results

* `Matrix.frobenius_norm_lie_diagonal_le_of_norm_le`: if `‖A i j‖ ≤ ‖B i j‖` for all `i`, `j`, then
  `‖⁅diagonal d, A⁆‖ ≤ ‖⁅diagonal d, B⁆‖`.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {n : Type*} [Fintype n]

/-- If every entry of `A` has norm at most that of the corresponding entry of `B`, the same holds
for the Frobenius norms of their commutators with a diagonal matrix:
`‖⁅diagonal d, A⁆‖ ≤ ‖⁅diagonal d, B⁆‖`. -/
theorem frobenius_norm_lie_diagonal_le_of_norm_le {K : Type*} [NonUnitalSeminormedCommRing K]
    [NormMulClass K] [DecidableEq n] (d : n → K) {A B : Matrix n n K}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖⁅diagonal d, A⁆‖ ≤ ‖⁅diagonal d, B⁆‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_lie_diagonal_sq,
    frobenius_norm_lie_diagonal_sq]
  gcongr with i _ j _
  exact h i j

end Matrix
