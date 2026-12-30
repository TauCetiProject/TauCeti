/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Gram.RCLike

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
discrete-series matrix coefficients near the maximal compact subgroup. The same block identity
bounds the noncompact part by the determinant of the compact part.

For such `A`, the distance from `A` to the identity is related to both the noncompact part and
the real trace correction: row by row, `2 * re ((A - 1) i i)` is expressed through the noncompact
entries of row `i` and the entries of row `i` of `A - 1`, and summing gives
`‖A - 1‖ ^ 2 = 2 * ‖noncompactPart ε A‖ ^ 2 - 2 * re (trace (A - 1))`. Weighting the rows yields
a bound on `a * ‖diagonal v * (A - 1)‖ ^ 2 + 2 * re (trace (diagonal w * (A - 1)))` by
`2 * C * ‖noncompactPart ε A‖ ^ 2`, combining the weighted distance to `1` and real trace term.

## Main results

* `Matrix.frobenius_norm_sq_eq_norm_compactPart_sq_add_norm_noncompactPart_sq`:
  `‖A‖ ^ 2 = ‖compactPart ε A‖ ^ 2 + ‖noncompactPart ε A‖ ^ 2`.
* `frobenius_norm_sq_eq_card_add_two_mul_norm_noncompactPart_sq_of_conjTranspose_mul_mul_eq`:
  `‖A‖ ^ 2 = Fintype.card n + 2 * ‖noncompactPart ε A‖ ^ 2`.
* `Matrix.one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq`:
  `1 + ‖noncompactPart ε A‖ ^ 2 ≤ ‖det (compactPart ε A)‖ ^ 2`.
* `Matrix.det_compactPart_ne_zero`: `det (compactPart ε A) ≠ 0` for `A` preserving
  `diagonal (fun i ↦ (ε i : 𝕜))`.
* `TauCeti.two_mul_re_sub_one_apply_of_conjTranspose_mul_mul_eq`:
  `2 * re ((A - 1) i i) = 2 * ∑ j, ‖noncompactPart ε A i j‖ ^ 2 - ∑ j, ‖(A - 1) i j‖ ^ 2`.
* `TauCeti.frobenius_norm_sub_one_sq_of_conjTranspose_mul_mul_eq`:
  `‖A - 1‖ ^ 2 = 2 * ‖noncompactPart ε A‖ ^ 2 - 2 * re (trace (A - 1))`.
* `TauCeti.mul_frobenius_norm_diagonal_mul_sub_one_sq_add_two_mul_re_trace_le`:
  `a * ‖diagonal v * (A - 1)‖ ^ 2 + 2 * re (trace (diagonal w * (A - 1))) ≤
  2 * C * ‖noncompactPart ε A‖ ^ 2` whenever `a * v i ^ 2 ≤ w i` on every nonzero row `i` of
  `A - 1` and `w i ≤ C` at every nonzero entry `(i, j)` of `noncompactPart ε A`.
* `TauCeti.frobenius_norm_noncompactPart_diagonal_mul_conjTranspose_mul_diagonal`,
  `TauCeti.frobenius_norm_noncompactPart_eq_of_conjTranspose_mul_diagonal_mul_eq`:
  invariance of `‖noncompactPart ε ·‖` under the `J`-adjoint `A ↦ J * Aᴴ * J` and under right
  inversion of a `J`-preserving matrix (`Aᴴ * J * A = J`, `A * B = 1`).
* `TauCeti.frobenius_norm_noncompactPart_mul_of_noncompactPart_eq_zero`: invariance of
  `‖noncompactPart ε ·‖` under left multiplication by a `J`-preserving matrix with zero noncompact
  part.

## References

* `Matrix.one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq` is adapted from the
  proof of `New.DiscreteSeries.norm_dsCoeff_pow_four_le` in
  `src/New/Appendix/DiscreteSeries/Localization.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
  which descends from grh-lean.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `New.DiscreteSeries.noncompactPart`,
  `two_mul_re_sub_one_apply`, `norm_sub_one_sq`, `norm_sq_add_re_trace_le`, and
  `norm_noncompactPart_inv` in `src/New/Appendix/DiscreteSeries/Localization.lean`, generalized to
  arbitrary sign types, `RCLike` / seminormed star rings, and real weights.
  `TauCeti.frobenius_norm_noncompactPart_mul_of_noncompactPart_eq_zero` is adapted from
  `norm_noncompactPart_mul_of_mem_blockDiagAlg` in the same file.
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

open scoped ComplexOrder in
/-- **The block diagonal part controls the noncompact part.** Let `A` preserve the Hermitian form of
signs `ε`, with block diagonal part `a` and noncompact part `y`. Then `1 + ‖y‖ ^ 2 ≤ |det a| ^ 2` in
the Frobenius norm, because `aᴴ a = 1 + yᴴ y`. -/
theorem one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq {n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] {ε : n → ℤˣ} {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜))) :
    1 + ‖noncompactPart ε A‖ ^ 2 ≤ ‖(compactPart ε A).det‖ ^ 2 := by
  have h := (posSemidef_conjTranspose_mul_self
    (noncompactPart ε A)).one_add_re_trace_le_re_det_one_add
  rwa [re_trace_conjTranspose_mul_self,
    ← conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq ε hA,
    det_conjTranspose_mul_self, RCLike.ofReal_re] at h

/-- **The compact part of a form-preserving matrix is invertible.** If `A` preserves the
Hermitian form `diagonal (fun i ↦ (ε i : 𝕜))`, then
`1 + ‖noncompactPart ε A‖ ^ 2 ≤ ‖(compactPart ε A).det‖ ^ 2`
(`Matrix.one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq`), so
`(compactPart ε A).det ≠ 0`. -/
theorem det_compactPart_ne_zero {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {ε : n → ℤˣ} {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜))) :
    (compactPart ε A).det ≠ 0 := by
  intro h
  have hle := one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq hA
  rw [h, norm_zero, zero_pow two_ne_zero] at hle
  exact not_lt.2 hle (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))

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
  have hJJ : J * J = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have h_rev : (Aᴴ)ᴴ * J * Aᴴ = J := by
    rw [conjTranspose_conjTranspose]
    exact (Units.mul_unit_mul_eq_iff_mul_inv_mul_eq ⟨J, J, hJJ, hJJ⟩).mp hA
  have h_gram : (compactPart ε A * (compactPart ε A)ᴴ) i i =
      (1 + noncompactPart ε A * (noncompactPart ε A)ᴴ) i i := by
    have hg :=
      conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq ε h_rev
    rw [conjTranspose_compactPart, conjTranspose_noncompactPart, conjTranspose_conjTranspose,
      ← conjTranspose_compactPart, ← conjTranspose_noncompactPart] at hg
    exact congrFun (congrFun hg i) i
  have h_signed : ∑ j : n, ‖A i j‖ ^ 2 = 1 + 2 * ∑ j : n, ‖noncompactPart ε A i j‖ ^ 2 := by
    have h_re := congrArg RCLike.re h_gram
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply_eq, conjTranspose_apply,
      map_add, map_sum, RCLike.one_re, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re] at h_re
    have h_split (j : n) :
        ‖A i j‖ ^ 2 = ‖compactPart ε A i j‖ ^ 2 + ‖noncompactPart ε A i j‖ ^ 2 := by
      by_cases h : ε i = ε j <;> simp [h]
    simp_rw [h_split, Finset.sum_add_distrib, h_re]
    ring
  have h_shift (j : n) :
      ‖(A - 1) i j‖ ^ 2 = ‖A i j‖ ^ 2 + if i = j then 1 - 2 * RCLike.re (A i i) else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.sub_apply, Matrix.one_apply_eq, ↓reduceIte, ← RCLike.normSq_eq_def',
        RCLike.normSq_sub, map_one, mul_one]
      ring
    · simp [hij]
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
2 * C * ‖noncompactPart ε A‖ ^ 2`, provided `a * v i ^ 2 ≤ w i` for every row `i` where `A - 1`
has a nonzero entry (`h_lower`), and `w i ≤ C` for every `(i, j)` where `noncompactPart ε A i j ≠ 0`
(`h_upper`). -/
theorem mul_frobenius_norm_diagonal_mul_sub_one_sq_add_two_mul_re_trace_le {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (ε : n → ℤˣ) {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜)))
    (a C : ℝ) (v w : n → ℝ) (h_lower : ∀ i : n, (∃ j : n, (A - 1) i j ≠ 0) → a * v i ^ 2 ≤ w i)
    (h_upper : ∀ i j : n, noncompactPart ε A i j ≠ 0 → w i ≤ C) :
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
    by_cases h : noncompactPart ε A i j = 0
    · rw [h]
      simp
    · exact mul_le_mul_of_nonneg_right (h_upper i j h) (sq_nonneg _)
  rw [h_trace, h_norm, Matrix.frobenius_norm_sq_eq_sum_norm_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h_weight : a * v i ^ 2 * ∑ j : n, ‖(A - 1) i j‖ ^ 2 ≤ w i * ∑ j : n, ‖(A - 1) i j‖ ^ 2 := by
    by_cases h : ∃ j : n, (A - 1) i j ≠ 0
    · exact mul_le_mul_of_nonneg_right (h_lower i h)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖(A - 1) i j‖)
    · push Not at h
      simp [h]
  linarith [h_noncompact i]

/-- Over a seminormed ring `K` with `[StarAddMonoid K]` and `[NormedStarGroup K]`, the `J`-adjoint
`J * Aᴴ * J` (for `J = diagonal (fun i ↦ (ε i : K))`) has the same noncompact-part Frobenius norm
as `A`. -/
theorem frobenius_norm_noncompactPart_diagonal_mul_conjTranspose_mul_diagonal
    {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedRing K]
    [StarAddMonoid K] [NormedStarGroup K] (ε : n → ℤˣ) (A : Matrix n n K) :
    ‖noncompactPart ε (diagonal (fun i ↦ (ε i : K)) * Aᴴ * diagonal (fun i ↦ (ε i : K)))‖ =
      ‖noncompactPart ε A‖ := by
  rw [noncompactPart_diagonal_mul_mul_diagonal, norm_neg, ← conjTranspose_noncompactPart,
    Matrix.frobenius_norm_conjTranspose]

/-- For a matrix `A` preserving `J = diagonal (fun i ↦ (ε i : K))` (`Aᴴ * J * A = J`) with right
inverse `B` (`A * B = 1`), the noncompact parts of `B` and `A` have the same Frobenius norm. -/
theorem frobenius_norm_noncompactPart_eq_of_conjTranspose_mul_diagonal_mul_eq
    {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedRing K]
    [StarAddMonoid K] [NormedStarGroup K] {ε : n → ℤˣ} {A B : Matrix n n K}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : K)) * A = diagonal (fun i ↦ (ε i : K)))
    (hAB : A * B = 1) :
    ‖noncompactPart ε B‖ = ‖noncompactPart ε A‖ := by
  let J : Matrix n n K := diagonal fun i ↦ (ε i : K)
  have hJ : J * J = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have hB : B = J * Aᴴ * J := by
    calc B = (J * J) * B := by rw [hJ, Matrix.one_mul]
      _ = J * (Aᴴ * J * A) * B := by rw [hA]
      _ = J * Aᴴ * J * (A * B) := by simp only [Matrix.mul_assoc]
      _ = J * Aᴴ * J := by rw [hAB, Matrix.mul_one]
  rw [hB]
  exact frobenius_norm_noncompactPart_diagonal_mul_conjTranspose_mul_diagonal ε A

/-- Let `K` preserve `J = diagonal (fun i ↦ (ε i : 𝕜))` (`Kᴴ * J * K = J`) and have zero noncompact
part, so that `K` is unitary and block diagonal. Then left multiplication by `K` does not change the
Frobenius norm of the noncompact part. -/
theorem frobenius_norm_noncompactPart_mul_of_noncompactPart_eq_zero
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {ε : n → ℤˣ} {K : Matrix n n 𝕜}
    (hK : Kᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * K = diagonal (fun i ↦ (ε i : 𝕜)))
    (h_nc : noncompactPart ε K = 0) (A : Matrix n n 𝕜) :
    ‖noncompactPart ε (K * A)‖ = ‖noncompactPart ε A‖ := by
  have h_c : compactPart ε K = K := by
    simpa [h_nc] using compactPart_add_noncompactPart ε K
  have h_unit : K ∈ unitaryGroup n 𝕜 := by
    have h := conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq ε hK
    rw [h_c, h_nc, Matrix.mul_zero, add_zero] at h
    exact mem_unitaryGroup_iff'.2 h
  rw [noncompactPart_mul_of_compactPart_eq_left h_c]
  exact UnitaryGroup.frobenius_norm_mul_left ⟨K, h_unit⟩ _

end TauCeti
