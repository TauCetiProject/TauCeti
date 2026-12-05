/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart

/-!
# Frobenius-norm identities for compact and noncompact block parts

Over any seminormed additive commutative group, the compact and noncompact block parts
`Matrix.compactPart ε A` and `Matrix.noncompactPart ε A` are orthogonal in
Frobenius norm (`‖A‖ ^ 2 = ‖compactPart ε A‖ ^ 2 + ‖noncompactPart ε A‖ ^ 2`). For a matrix `A`
over an `RCLike` field `𝕜` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))` (`Aᴴ * J * A = J`),
combining Frobenius Pythagoras with the algebraic block identity
`Matrix.conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq`
gives
`‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2`, which governs the localization of
discrete-series matrix coefficients near the maximal compact subgroup.

## Main results

* `Matrix.frobenius_norm_sq_eq_norm_compactPart_sq_add_norm_noncompactPart_sq`:
  `‖A‖ ^ 2 = ‖compactPart ε A‖ ^ 2 + ‖noncompactPart ε A‖ ^ 2`.
* `frobenius_norm_sq_eq_card_add_two_mul_norm_noncompactPart_sq_of_conjTranspose_mul_mul_eq`:
  `‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `New.DiscreteSeries.noncompactPart`
  and its Frobenius-norm identities in `src/New/Appendix/DiscreteSeries/Localization.lean`,
  generalized to arbitrary sign types and `RCLike` scalars.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Matrix

/-- Frobenius-norm Pythagoras for the compact and noncompact parts. -/
theorem frobenius_norm_sq_eq_norm_compactPart_sq_add_norm_noncompactPart_sq {n α E : Type*}
    [DecidableEq α] [Fintype n] [SeminormedAddCommGroup E] (ε : n → α) (A : Matrix n n E) :
    ‖A‖ ^ 2 = ‖compactPart ε A‖ ^ 2 + ‖noncompactPart ε A‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_sq_eq_sum_norm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ε i = ε j <;> simp [h]

/-- For `A` over an `RCLike` field `𝕜` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))`
(`Aᴴ * J * A = J`), `‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_card_add_two_mul_norm_noncompactPart_sq_of_conjTranspose_mul_mul_eq
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (ε : n → ℤˣ) {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜))) :
    ‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_norm_compactPart_sq_add_norm_noncompactPart_sq ε A,
    Matrix.frobenius_norm_sq_eq_card_add_of_conjTranspose_mul_self_eq
      (conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq ε hA),
    two_mul, add_assoc]

end Matrix
