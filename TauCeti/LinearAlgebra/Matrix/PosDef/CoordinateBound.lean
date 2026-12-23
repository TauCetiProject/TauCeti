/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.Data.Matrix.DotProduct

/-!
# Coordinate bounds for definite quadratic forms and their isometries

For a positive definite matrix `S` over a linearly ordered field, every coordinate of a vector is
controlled by its quadratic value: `c k ^ 2 ≤ (c ⬝ᵥ S *ᵥ c) * S⁻¹ k k`, and summing over `k`,

  `c ⬝ᵥ c ≤ (c ⬝ᵥ S *ᵥ c) * trace S⁻¹`.

Indeed `c k = c ⬝ᵥ S *ᵥ u` for the column `u = S⁻¹ eₖ`, whose quadratic value is `S⁻¹ k k`, so
this is the Cauchy–Schwarz inequality for the inner product given by `S`. The trace bound is
weaker than the eigenvalue bound `λ_min(S) (c ⬝ᵥ c) ≤ c ⬝ᵥ S *ᵥ c`, since
`λ_min(S)⁻¹ ≤ trace S⁻¹`, but its right side is a rational expression in the entries of `S`, so it
is explicit over `ℚ`.

Applied to the columns `vᵢ` of a matrix `P` with `Pᵀ * Q * P = Q'`, whose quadratic values are
the diagonal entries `Q' i i`, it bounds every column of an isometry between definite forms
explicitly: `vᵢ ⬝ᵥ vᵢ ≤ Q' i i * trace Q⁻¹`. For negative definite `Q` both factors on the right
change sign, so the same bound holds. For integer matrices this bounds every entry of an integral
isometry between two definite integral forms by an explicit rational number, so that all such
isometries can be listed by a finite search.

## Main results

* `Matrix.PosDef.sq_le_dotProduct_mulVec_mul_inv_apply`: `c k ^ 2 ≤ (c ⬝ᵥ S *ᵥ c) * S⁻¹ k k`.
* `Matrix.PosDef.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv`:
  `c ⬝ᵥ c ≤ (c ⬝ᵥ S *ᵥ c) * trace S⁻¹`.
* `Matrix.exists_pos_mul_sum_sq_le_dotProduct_mulVec`: uniform positivity,
  `c ∑ᵢ xᵢ² ≤ x ⬝ᵥ S *ᵥ x` for some `c > 0`, for any `S`, symmetric or not, with positive
  quadratic form.
* `Matrix.PosDef.dotProduct_col_self_le_mul_trace_inv` and
  `Matrix.dotProduct_col_self_le_mul_trace_inv_of_posDef_neg`: the column bound
  `vᵢ ⬝ᵥ vᵢ ≤ Q' i i * trace Q⁻¹` for `Pᵀ * Q * P = Q'` with `Q` positive, respectively negative,
  definite.
* `Matrix.PosDef.intCast_dotProduct_col_self_le_mul_trace_inv` and
  `Matrix.intCast_dotProduct_col_self_le_mul_trace_inv_of_posDef_neg`: the same bounds for
  integer matrices, with the trace of the rational inverse.

## References

* S. Bastl et al., *Algorithms in 4-manifold topology*, arXiv:2411.08775v2, §6, proof of
  Lemma 6.5.
-/

public section

open scoped Matrix

namespace Matrix

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [StarRing K]

namespace PosDef

/-- **A positive definite quadratic form bounds each coordinate.** For positive definite `S`,
`c k ^ 2 ≤ (c ⬝ᵥ S *ᵥ c) * S⁻¹ k k`. -/
theorem sq_le_dotProduct_mulVec_mul_inv_apply {S : Matrix m m K} (hS : S.PosDef) (c : m → K)
    (k : m) : c k ^ 2 ≤ (c ⬝ᵥ S *ᵥ c) * S⁻¹ k k := by
  have : Nonempty m := ⟨k⟩
  have := hS.trivialStar
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  set u : m → K := S⁻¹ *ᵥ Pi.single k 1
  have hSu : S *ᵥ u = Pi.single k 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv S hdet, one_mulVec]
  have hcu : c ⬝ᵥ S *ᵥ u = c k := by rw [hSu, dotProduct_single_one]
  have huu : u ⬝ᵥ S *ᵥ u = S⁻¹ k k := by
    rw [hSu, dotProduct_single_one]
    simp [u]
  have hCS := hS.star_dotProduct_mulVec_mul_le c u
  simp only [star_trivial] at hCS
  rwa [hcu, huu, ← sq] at hCS

/-- **The trace of the inverse bounds the squared length by the quadratic value.** For positive
definite `S`, `c ⬝ᵥ c ≤ (c ⬝ᵥ S *ᵥ c) * trace S⁻¹`. -/
theorem dotProduct_self_le_dotProduct_mulVec_mul_trace_inv {S : Matrix m m K} (hS : S.PosDef)
    (c : m → K) : c ⬝ᵥ c ≤ (c ⬝ᵥ S *ᵥ c) * S⁻¹.trace := by
  rw [trace, Finset.mul_sum, dotProduct]
  exact Finset.sum_le_sum fun k _ ↦ by
    simpa [sq] using hS.sq_le_dotProduct_mulVec_mul_inv_apply c k

end PosDef

omit [DecidableEq m] [StarRing K] in
/-- **A positive quadratic form is uniformly positive.** If `0 < x ⬝ᵥ S *ᵥ x` for every `x ≠ 0`,
then there is `c > 0` with `c ∑ᵢ xᵢ² ≤ x ⬝ᵥ S *ᵥ x` for every vector `x`. The matrix `S` need not
be symmetric: the form only sees `S + Sᵀ`. -/
theorem exists_pos_mul_sum_sq_le_dotProduct_mulVec {S : Matrix m m K}
    (hS : ∀ x : m → K, x ≠ 0 → 0 < x ⬝ᵥ S *ᵥ x) :
    ∃ c > 0, ∀ x : m → K, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ S *ᵥ x := by
  classical
  let : StarRing K := starRingOfComm
  have : TrivialStar K := ⟨fun _ ↦ rfl⟩
  have hform (x : m → K) : x ⬝ᵥ (S + Sᵀ) *ᵥ x = 2 * (x ⬝ᵥ S *ᵥ x) := by
    rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, two_mul]
  have hpos : (S + Sᵀ).PosDef := posDef_iff_dotProduct_mulVec.2
    ⟨isHermitian_iff_isSymm.mpr (isSymm_add_transpose_self S), fun x hx ↦ by
        rw [star_trivial, hform]
        exact mul_pos two_pos (hS x hx)⟩
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨1, one_pos, fun x ↦ by simp [dotProduct, Finset.univ_eq_empty]⟩
  have ht : 0 < (S + Sᵀ)⁻¹.trace := hpos.inv.trace_pos
  refine ⟨(2 * (S + Sᵀ)⁻¹.trace)⁻¹, inv_pos.2 (mul_pos two_pos ht), fun x ↦ ?_⟩
  have h := hpos.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv x
  rw [hform] at h
  rw [inv_mul_le_iff₀ (mul_pos two_pos ht)]
  calc ∑ i, x i ^ 2 = x ⬝ᵥ x := (dotProduct_self_eq_sum_sq x).symm
    _ ≤ _ := h
    _ = _ := by ring

/-- **Columns of an isometry into a positive definite form are bounded.** If `Pᵀ * Q * P = Q'`
with `Q` positive definite, then the `i`-th column `vᵢ` of `P` satisfies
`vᵢ ⬝ᵥ vᵢ ≤ Q' i i * trace Q⁻¹`. -/
theorem PosDef.dotProduct_col_self_le_mul_trace_inv {Q : Matrix m m K} (hQ : Q.PosDef)
    {P : Matrix m n K} {Q' : Matrix n n K} (hP : Pᵀ * Q * P = Q') (i : n) :
    P.col i ⬝ᵥ P.col i ≤ Q' i i * Q⁻¹.trace := by
  have h := hQ.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv (P.col i)
  rw [← hP, mul_mul_apply]
  simpa only [col_def] using h

/-- **Columns of an isometry into a negative definite form are bounded.** If `Pᵀ * Q * P = Q'`
with `-Q` positive definite, then the `i`-th column `vᵢ` of `P` satisfies
`vᵢ ⬝ᵥ vᵢ ≤ Q' i i * trace Q⁻¹`; both factors on the right are nonpositive. -/
theorem dotProduct_col_self_le_mul_trace_inv_of_posDef_neg {Q : Matrix m m K} (hQ : (-Q).PosDef)
    {P : Matrix m n K} {Q' : Matrix n n K} (hP : Pᵀ * Q * P = Q') (i : n) :
    P.col i ⬝ᵥ P.col i ≤ Q' i i * Q⁻¹.trace := by
  have hdet : IsUnit (-Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hinv : Q⁻¹ = -(-Q)⁻¹ := inv_eq_left_inv <| by
    rw [neg_mul_comm, nonsing_inv_mul _ hdet]
  have hP' : Pᵀ * -Q * P = -Q' := by rw [Matrix.mul_neg, Matrix.neg_mul, hP]
  simpa [hinv, trace_neg] using hQ.dotProduct_col_self_le_mul_trace_inv hP' i

/-- **Columns of an integral isometry into a positive definite form are bounded.** If integer
matrices satisfy `Pᵀ * Q * P = Q'` with `Q` positive definite, then the `i`-th column `vᵢ` of `P`
satisfies `vᵢ ⬝ᵥ vᵢ ≤ Q' i i * trace Q⁻¹`, the inverse taken over `ℚ`. -/
theorem PosDef.intCast_dotProduct_col_self_le_mul_trace_inv {Q : Matrix m m ℤ} (hQ : Q.PosDef)
    {P : Matrix m n ℤ} {Q' : Matrix n n ℤ} (hP : Pᵀ * Q * P = Q') (i : n) :
    ((P.col i ⬝ᵥ P.col i : ℤ) : ℚ) ≤ Q' i i * (Q.map (Int.cast : ℤ → ℚ))⁻¹.trace := by
  simpa [dotProduct] using
    (Matrix.posDef_map_intCast_iff (K := ℚ).2 hQ).dotProduct_col_self_le_mul_trace_inv
      (P := P.map (↑)) (Q' := Q'.map (↑))
      (by rw [← hP, map_mul_intCast, map_mul_intCast, transpose_map]) i

/-- **Columns of an integral isometry into a negative definite form are bounded.** If integer
matrices satisfy `Pᵀ * Q * P = Q'` with `-Q` positive definite, then the `i`-th column `vᵢ` of
`P` satisfies `vᵢ ⬝ᵥ vᵢ ≤ Q' i i * trace Q⁻¹`, the inverse taken over `ℚ`. -/
theorem intCast_dotProduct_col_self_le_mul_trace_inv_of_posDef_neg {Q : Matrix m m ℤ}
    (hQ : (-Q).PosDef) {P : Matrix m n ℤ} {Q' : Matrix n n ℤ} (hP : Pᵀ * Q * P = Q') (i : n) :
    ((P.col i ⬝ᵥ P.col i : ℤ) : ℚ) ≤ Q' i i * (Q.map (Int.cast : ℤ → ℚ))⁻¹.trace := by
  have hQ' : (-Q.map (Int.cast : ℤ → ℚ)).PosDef := by
    rw [← Matrix.map_neg _ fun a ↦ Int.cast_neg a]
    exact Matrix.posDef_map_intCast_iff.2 hQ
  simpa [dotProduct] using dotProduct_col_self_le_mul_trace_inv_of_posDef_neg hQ'
    (P := P.map (↑)) (Q' := Q'.map (↑))
    (by rw [← hP, map_mul_intCast, map_mul_intCast, transpose_map]) i

end Matrix
