/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Basic

/-!
# Spectral parameter of a rotation map

Using the normalized adjacency matrix `TauCeti.normAdj`, we define the variational
parameter `TauCeti.secondEigenvalue` and prove `TauCeti.secondEigenvalue_nonneg`.

## References

* O. Reingold, S. Vadhan, and A. Wigderson, *Entropy waves, the zig-zag graph product,
  and new constant-degree expanders*, Ann. of Math. 155 (2002), Definition 2.2.
-/

public section

open scoped BigOperators Matrix

namespace TauCeti

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]

/-- The supremum of the absolute quadratic form of `normAdj R` over real vectors
with coordinate sum zero and squared Euclidean norm at most one. -/
noncomputable def secondEigenvalue (R : V × P → V × P) : ℝ :=
  sSup {a : ℝ | ∃ x : V → ℝ, (∑ v, x v) = 0 ∧ (∑ v, (x v) ^ 2) ≤ 1 ∧
    a = |x ⬝ᵥ (normAdj R *ᵥ x)|}

/-- The variational parameter `secondEigenvalue R` is nonnegative, since the zero
vector is admissible and its quadratic form is zero. -/
@[simp] theorem secondEigenvalue_nonneg (R : V × P → V × P) : 0 ≤ secondEigenvalue R := by
  rw [secondEigenvalue]
  refine Real.sSup_nonneg' ⟨0, ?_, le_rfl⟩
  exact ⟨0, by simp, by simp, by simp⟩

end TauCeti
