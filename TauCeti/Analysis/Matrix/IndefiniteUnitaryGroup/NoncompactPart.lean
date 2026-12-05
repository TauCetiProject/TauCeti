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

For such `A`, the distance from `A` to the identity is likewise controlled by the noncompact part:
row by row, `2 * re ((A - 1) i i)` is expressed through the noncompact entries of row `i` and the
entries of row `i` of `A - 1`, and summing gives
`‖A - 1‖ ^ 2 = 2 * ‖noncompactPart ε A‖ ^ 2 - 2 * re (trace (A - 1))`. Weighting the rows yields
a bound on `a * ‖diagonal v * (A - 1)‖ ^ 2 + 2 * re (trace (diagonal w * (A - 1)))` by
`2 * C * ‖noncompactPart ε A‖ ^ 2`: this is the localization of `A` near the compact subgroup.

## Main results

* `Matrix.frobenius_norm_sq_eq_norm_compactPart_sq_add_norm_noncompactPart_sq`:
  `‖A‖ ^ 2 = ‖compactPart ε A‖ ^ 2 + ‖noncompactPart ε A‖ ^ 2`.
* `frobenius_norm_sq_eq_card_add_two_mul_norm_noncompactPart_sq_of_conjTranspose_mul_mul_eq`:
  `‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2`.
* `TauCeti.two_mul_re_sub_one_apply_of_conjTranspose_mul_mul_eq`:
  `2 * re ((A - 1) i i) = 2 * ∑ j, ‖noncompactPart ε A i j‖ ^ 2 - ∑ j, ‖(A - 1) i j‖ ^ 2`.
* `TauCeti.frobenius_norm_sub_one_sq_of_conjTranspose_mul_mul_eq`:
  `‖A - 1‖ ^ 2 = 2 * ‖noncompactPart ε A‖ ^ 2 - 2 * re (trace (A - 1))`.
* `TauCeti.mul_frobenius_norm_diagonal_mul_sub_one_sq_add_two_mul_re_trace_le`:
  `a * ‖diagonal v * (A - 1)‖ ^ 2 + 2 * re (trace (diagonal w * (A - 1))) ≤
  2 * C * ‖noncompactPart ε A‖ ^ 2` whenever `a * v i ^ 2 ≤ w i` for all `i` and `w i ≤ C` for
  every row `i` meeting an off-block entry.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `New.DiscreteSeries.noncompactPart`,
  `two_mul_re_sub_one_apply`, `norm_sub_one_sq`, and `norm_sq_add_re_trace_le` in
  `src/New/Appendix/DiscreteSeries/Localization.lean`, generalized to arbitrary sign types,
  `RCLike` scalars, and real weights.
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

namespace TauCeti

/-- Row-wise `A - 1` identity: for `A` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))`
(`Aᴴ * J * A = J`) and every row `i`,
`2 * re ((A - 1) i i) = 2 * ∑ j, ‖noncompactPart ε A i j‖ ^ 2 - ∑ j, ‖(A - 1) i j‖ ^ 2`. -/
theorem two_mul_re_sub_one_apply_of_conjTranspose_mul_mul_eq {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (ε : n → ℤˣ) {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜))) (i : n) :
    2 * RCLike.re ((A - 1) i i) =
      2 * ∑ j : n, ‖noncompactPart ε A i j‖ ^ 2 - ∑ j : n, ‖(A - 1) i j‖ ^ 2 := by
  set J : Matrix n n 𝕜 := diagonal fun a ↦ (ε a : 𝕜)
  have h_form : A * (J * Aᴴ * J) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_diagonal_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul_eq ε hA,
      diagonal_units_coe_mul_self]
  have h_signed : ∑ j : n, (‖A i j‖ ^ 2 - 2 * ‖noncompactPart ε A i j‖ ^ 2) = 1 := by
    have h_entry : RCLike.re ((A * (J * Aᴴ * J)) i i) = 1 := by simp [h_form]
    rw [← h_entry, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : A i j * (J * Aᴴ * J) j i =
        ((ε j : 𝕜) * (ε i : 𝕜)) * (A i j * starRingEnd 𝕜 (A i j)) := by
      simp only [J, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
        RCLike.star_def]
      ring
    rw [hmul, RCLike.mul_conj]
    rcases Int.units_eq_one_or (ε i) with hi | hi <;>
      rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hi, hj, two_mul]
  have h_shift (j : n) :
      ‖(A - 1) i j‖ ^ 2 = ‖A i j‖ ^ 2 + if i = j then 1 - 2 * RCLike.re (A i i) else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · have hsq (z : 𝕜) : ‖z‖ ^ 2 = RCLike.re (z * starRingEnd 𝕜 z) := by
        rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, ↓reduceIte, hsq, sub_mul, mul_sub,
        map_sub, map_one, mul_one, one_mul, RCLike.one_re, RCLike.conj_re]
      ring
    · simp [hij]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h_signed
  rw [Finset.sum_congr rfl fun j _ ↦ h_shift j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.sub_apply, Matrix.one_apply_eq, map_sub, RCLike.one_re]
  linarith

/-- For `A` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))` (`Aᴴ * J * A = J`),
`‖A - 1‖ ^ 2 = 2 * ‖noncompactPart ε A‖ ^ 2 - 2 * RCLike.re (A - 1).trace`. -/
theorem frobenius_norm_sub_one_sq_of_conjTranspose_mul_mul_eq {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (ε : n → ℤˣ) {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜))) :
    ‖A - 1‖ ^ 2 = 2 * ‖noncompactPart ε A‖ ^ 2 - 2 * RCLike.re (A - 1).trace := by
  have h_one : ‖(1 : Matrix n n 𝕜)‖ ^ 2 = Fintype.card n := by
    simpa using frobenius_norm_sq_eq_card_add_of_conjTranspose_mul_self_eq
      (A := (1 : Matrix n n 𝕜)) (B := (0 : Matrix n n 𝕜)) (by simp)
  rw [norm_sub_sq_real, frobenius_real_inner_one_right,
    frobenius_norm_sq_eq_card_add_two_mul_norm_noncompactPart_sq_of_conjTranspose_mul_mul_eq ε hA,
    h_one, trace_sub, trace_one, map_sub, RCLike.natCast_re]
  ring

/-- Weighted localization bound: for `A` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))`
(`Aᴴ * J * A = J`), real constants `a`, `C` and real row weights `v`, `w`,
`a * ‖diagonal v * (A - 1)‖ ^ 2 + 2 * re (trace (diagonal w * (A - 1))) ≤
2 * C * ‖noncompactPart ε A‖ ^ 2`, provided `a * v i ^ 2 ≤ w i` for every row `i`
(`h_lower`), and `w i ≤ C` for every row `i` that meets an off-block entry, i.e. has some `j`
with `ε i ≠ ε j` (`h_upper`). -/
theorem mul_frobenius_norm_diagonal_mul_sub_one_sq_add_two_mul_re_trace_le {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (ε : n → ℤˣ) {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜)))
    (a C : ℝ) (v w : n → ℝ) (h_lower : ∀ i : n, a * v i ^ 2 ≤ w i)
    (h_upper : ∀ i j : n, ε i ≠ ε j → w i ≤ C) :
    a * ‖diagonal (fun i ↦ (v i : 𝕜)) * (A - 1)‖ ^ 2 +
        2 * RCLike.re (diagonal (fun i ↦ (w i : 𝕜)) * (A - 1)).trace ≤
      2 * C * ‖noncompactPart ε A‖ ^ 2 := by
  have h_trace : 2 * RCLike.re (diagonal (fun i ↦ (w i : 𝕜)) * (A - 1)).trace =
      ∑ i : n, w i * (2 * ∑ j : n, ‖noncompactPart ε A i j‖ ^ 2 - ∑ j : n, ‖(A - 1) i j‖ ^ 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, map_sum, RCLike.re_ofReal_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination w i * two_mul_re_sub_one_apply_of_conjTranspose_mul_mul_eq ε hA i
  have h_norm : ‖diagonal (fun i ↦ (v i : 𝕜)) * (A - 1)‖ ^ 2 =
      ∑ i : n, v i ^ 2 * ∑ j : n, ‖(A - 1) i j‖ ^ 2 := by
    simp [Matrix.frobenius_norm_sq_eq_sum_norm_sq, Matrix.diagonal_mul, mul_pow, sq_abs,
      Finset.mul_sum]
  have h_noncompact (i : n) :
      w i * ∑ j : n, ‖noncompactPart ε A i j‖ ^ 2 ≤ C * ∑ j : n, ‖noncompactPart ε A i j‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne (ε i) (ε j) with hij | hij
    · simp [hij]
    · exact mul_le_mul_of_nonneg_right (h_upper i j hij) (sq_nonneg _)
  rw [h_trace, h_norm, Matrix.frobenius_norm_sq_eq_sum_norm_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := mul_le_mul_of_nonneg_right (h_lower i)
    (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg ‖(A - 1) i j‖)
  linarith [h_noncompact i]

end TauCeti
