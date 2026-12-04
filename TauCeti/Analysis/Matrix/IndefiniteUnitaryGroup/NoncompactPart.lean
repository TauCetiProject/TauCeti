/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Compact and noncompact block parts of indefinite unitary matrices

Given `ε : n → α`, every `n × n` matrix `A` splits into its **compact part**
`TauCeti.Matrix.compactPart ε A` (entries `(i, j)` with `ε i = ε j`) and its **noncompact part**
`TauCeti.Matrix.noncompactPart ε A` (entries with `ε i ≠ ε j`), satisfying Frobenius Pythagoras
`‖A‖ ^ 2 = ‖compactPart ε A‖ ^ 2 + ‖noncompactPart ε A‖ ^ 2`.

When `ε : n → ℤˣ` and `A` preserves `J = diagonal (fun i ↦ (ε i : R))` (`Aᴴ * J * A = J`),
the compact and noncompact blocks satisfy
`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`, and over
an `RCLike` field `𝕜`, `‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2` (used for
localizing discrete-series matrix coefficients near the maximal compact subgroup).

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `TauCeti.Matrix.noncompactPart` is adapted from
  `New.DiscreteSeries.noncompactPart` in `src/New/Appendix/DiscreteSeries/Localization.lean`,
  generalized to arbitrary sign types, star-rings, and `RCLike` scalars.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti.Matrix

variable {n α R : Type*} [DecidableEq α]

/-- The **compact part** of `A` for `ε : n → α`: entries `(i, j)` with `ε i = ε j`. -/
@[expose] def compactPart [Zero R] (ε : n → α) (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if ε i = ε j then A i j else 0

/-- The **noncompact part** of `A` for `ε : n → α`: entries `(i, j)` with `ε i ≠ ε j`. -/
@[expose] def noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if ε i ≠ ε j then A i j else 0

/-- Every matrix is the sum of its compact and noncompact parts. -/
theorem compactPart_add_noncompactPart [AddZeroClass R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε A + noncompactPart ε A = A := by
  ext i j; by_cases h : ε i = ε j <;> simp [compactPart, noncompactPart, h]

/-- Conjugate transpose commutes with `compactPart`. -/
@[simp] theorem conjTranspose_compactPart [AddMonoid R] [StarAddMonoid R] (ε : n → α)
    (A : Matrix n n R) : (compactPart ε A)ᴴ = compactPart ε Aᴴ := by
  ext i j; by_cases h : ε i = ε j <;> simp [compactPart, h, eq_comm]

/-- Conjugate transpose commutes with `noncompactPart`. -/
@[simp] theorem conjTranspose_noncompactPart [AddMonoid R] [StarAddMonoid R] (ε : n → α)
    (A : Matrix n n R) : (noncompactPart ε A)ᴴ = noncompactPart ε Aᴴ := by
  ext i j; by_cases h : ε i = ε j <;> simp [noncompactPart, h, eq_comm]

/-- Frobenius-norm Pythagoras for the compact and noncompact parts. -/
theorem frobenius_norm_sq_eq_compactPart_add_noncompactPart [Fintype n] {E : Type*}
    [SeminormedAddCommGroup E] (ε : n → α) (A : Matrix n n E) :
    ‖A‖ ^ 2 = ‖compactPart ε A‖ ^ 2 + ‖noncompactPart ε A‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_sq_eq_sum_norm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ε i = ε j <;> simp [compactPart, noncompactPart, h]

/-- For `A` preserving `J = diagonal (fun i ↦ (ε i : R))` (`Aᴴ * J * A = J`),
`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`. -/
theorem conjTranspose_compactPart_mul_compactPart [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] (ε : n → ℤˣ) {A : Matrix n n R}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : R)) * A = diagonal (fun i ↦ (ε i : R))) :
    (compactPart ε A)ᴴ * compactPart ε A =
      1 + (noncompactPart ε A)ᴴ * noncompactPart ε A := by
  ext i j
  by_cases hij : ε i = ε j
  · have hmul := congrArg (· * (ε j : R)) (congrFun (congrFun hA i) j)
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Finset.sum_mul,
      ite_mul, zero_mul, hij] at hmul
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
    have h1 : (if i = j then (1 : R) else 0) = if i = j then (ε j : R) * (ε j : R) else 0 := by
      rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hj]
    rw [h1, ← hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Int.units_eq_one_or (ε k) with hk | hk <;>
      rcases Int.units_eq_one_or (ε j) with hj | hj <;>
      simp [compactPart, noncompactPart, hij, hk, hj]
  · rw [Matrix.add_apply, Matrix.one_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hij (congrArg ε h)).elim), zero_add,
      Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : ε k = ε i <;> simp [compactPart, hk, hij],
      Finset.sum_eq_zero fun k _ ↦ by
        rcases Int.units_eq_one_or (ε k) with hk | hk <;>
          rcases Int.units_eq_one_or (ε i) with hi | hi <;>
          rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp_all [noncompactPart]]

/-- For `A` over an `RCLike` field `𝕜` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))`
(`Aᴴ * J * A = J`), `‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_card_add_two_mul_noncompactPart [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (ε : n → ℤˣ) {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜))) :
    ‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_compactPart_add_noncompactPart ε A,
    Matrix.frobenius_norm_sq_eq_card_add_of_conjTranspose_mul_self_eq
      (conjTranspose_compactPart_mul_compactPart ε hA), two_mul, add_assoc]

end TauCeti.Matrix
