/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Gram.SumNormInnerSq

/-!
# The relative bound for unit vectors with small inner products

If `n` unit vectors of a real or complex inner product space of finite dimension `d` have
`‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` and `d α² < 1`, then `n ≤ d (1 - α²) / (1 - d α²)`.
The proof rearranges the Welch bound `n ≤ d (1 + (n - 1) α²)`
(`TauCeti.card_le_finrank_mul_one_add_mul_sq`). Equality holds, for example, for the six
diagonals of the icosahedron in `ℝ³` with `α = 1/√5`. A real equiangular family of `n` unit
vectors that spans the space, with `d < n` and a Seidel matrix with exactly two distinct
eigenvalues, attains equality:
`TauCeti.IsEquiangular.card_mul_eq_of_ncard_eigenvalues_seidelMatrix_eq_two`.

## Main statements

* `TauCeti.card_le_relativeBound`: the relative bound.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Proposition 10.6.3.
-/

public section

open Module

open scoped InnerProductSpace

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E]

/-- **The relative bound**: `n` unit vectors with `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` in a space of
finite dimension `d` with `d α² < 1` satisfy `n ≤ d (1 - α²) / (1 - d α²)`. -/
theorem card_le_relativeBound {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Fintype ι] {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) {α : ℝ}
    (hxα : ∀ i j, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ ≤ α) (hd : (finrank 𝕜 E : ℝ) * α ^ 2 < 1) :
    (Fintype.card ι : ℝ) ≤ finrank 𝕜 E * (1 - α ^ 2) / (1 - finrank 𝕜 E * α ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    refine div_nonneg ?_ (by linarith)
    rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ finrank 𝕜 E := by exact_mod_cast h0
      nlinarith [sq_nonneg α]
  have h := card_le_finrank_mul_one_add_mul_sq hx hxα
  rw [le_div_iff₀ (by linarith)]
  linear_combination h

end TauCeti
