/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Rank-one updates of positive definite matrices

For an invertible matrix `A` and vectors `u`, `v`, the Sherman–Morrison formula
`Matrix.inv_add_vecMulVec` expresses `(A + u vᵀ)⁻¹` through `A⁻¹`. Taking traces gives
`tr (A + u vᵀ)⁻¹ = tr A⁻¹ - vᵀ A⁻² u / (1 + vᵀ A⁻¹ u)`, which is
`Matrix.trace_inv_add_vecMulVec`; for the downdate `A - t v vᵀ` it reads
`tr (A - t v vᵀ)⁻¹ = tr A⁻¹ + t vᵀ A⁻² v / (1 - t vᵀ A⁻¹ v)`
(`Matrix.trace_inv_sub_smul_vecMulVec`).

For a real positive definite matrix `M`, the rank-one downdate `M - t v vᵀ` stays positive
definite exactly when `t vᵀ M⁻¹ v < 1` (`Matrix.PosDef.sub_smul_vecMulVec_iff`). The proof of
positivity is the Cauchy–Schwarz inequality `(vᵀ x)² ≤ (vᵀ M⁻¹ v)(xᵀ M x)` in the inner product
defined by `M`; for the converse, the downdate is not positive on `M⁻¹ v`.

These two facts control how the trace of the inverse of a positive definite matrix moves under a
rank-one change, as in the barrier potential argument of Batson, Spielman and Srivastava.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  §0.7.4 (the Sherman–Morrison–Woodbury formula).
* J. Batson, D. A. Spielman, N. Srivastava, *Twice-Ramanujan sparsifiers*, SIAM J. Comput. 41
  (2012), 1704–1721, proofs of Lemmas 3.3 and 3.4.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Trace form of the Sherman–Morrison formula.** For invertible `A` with
`1 + vᵀ A⁻¹ u ≠ 0`, `tr (A + u vᵀ)⁻¹ = tr A⁻¹ - vᵀ A⁻² u / (1 + vᵀ A⁻¹ u)`. -/
theorem trace_inv_add_vecMulVec {K : Type*} [Field K] {A : Matrix n n K} (hA : IsUnit A)
    (u v : n → K) (hd : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + vecMulVec u v)⁻¹.trace =
      A⁻¹.trace - v ⬝ᵥ (A⁻¹ ^ 2 *ᵥ u) / (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [inv_add_vecMulVec A hA u v (isUnit_iff_ne_zero.mpr hd), trace_sub, trace_smul,
    trace_vecMulVec, Ring.inverse_eq_inv', dotProduct_comm (A⁻¹ *ᵥ u), ← dotProduct_mulVec,
    mulVec_mulVec, sq, smul_eq_mul, inv_mul_eq_div]

/-- **Trace of the inverse of a rank-one downdate.** For invertible `A` with
`t vᵀ A⁻¹ v ≠ 1`, `tr (A - t v vᵀ)⁻¹ = tr A⁻¹ + t vᵀ A⁻² v / (1 - t vᵀ A⁻¹ v)`. -/
theorem trace_inv_sub_smul_vecMulVec {K : Type*} [Field K] {A : Matrix n n K} (hA : IsUnit A)
    (t : K) (v : n → K) (h : t * (v ⬝ᵥ (A⁻¹ *ᵥ v)) ≠ 1) :
    (A - t • vecMulVec v v)⁻¹.trace =
      A⁻¹.trace + t * (v ⬝ᵥ (A⁻¹ ^ 2 *ᵥ v)) / (1 - t * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  have hden : 1 + v ⬝ᵥ (A⁻¹ *ᵥ (-t • v)) = 1 - t * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
    simp only [mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  rw [sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec,
    trace_inv_add_vecMulVec hA _ _ (hden ▸ sub_ne_zero.mpr h.symm), hden]
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

namespace PosDef

variable {M : Matrix n n ℝ}

/-- **Rank-one downdates of a positive definite matrix.** For a real positive definite `M`, the
matrix `M - t v vᵀ` is positive definite exactly when `t vᵀ M⁻¹ v < 1`. -/
theorem sub_smul_vecMulVec_iff (hM : M.PosDef) (t : ℝ) (v : n → ℝ) :
    (M - t • vecMulVec v v).PosDef ↔ t * (v ⬝ᵥ (M⁻¹ *ᵥ v)) < 1 := by
  have hMu : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit)
  set q := v ⬝ᵥ (M⁻¹ *ᵥ v)
  have hq : 0 ≤ q := by simpa using hM.inv.posSemidef.dotProduct_mulVec_nonneg v
  -- The quadratic form of the downdate at `x` is `xᵀ M x - t (v ⬝ᵥ x)²`.
  have hform (x : n → ℝ) : star x ⬝ᵥ ((M - t • vecMulVec v v) *ᵥ x) =
      x ⬝ᵥ (M *ᵥ x) - t * (v ⬝ᵥ x) ^ 2 := by
    simp only [star_trivial, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [dotProduct_comm x v]
    ring
  constructor
  · intro h
    rcases eq_or_ne (M⁻¹ *ᵥ v) 0 with h0 | h0
    · simp [q, h0]
    -- At `x = M⁻¹ v` the form is `q (1 - t q)`, and `q ≥ 0`.
    have hpos := h.dotProduct_mulVec_pos h0
    rw [hform, mulVec_mulVec, hMu, one_mulVec, dotProduct_comm] at hpos
    nlinarith [mul_nonneg hq hq]
  · intro h
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · have hv : (vecMulVec v v).IsHermitian := by
        simpa using (posSemidef_vecMulVec_self_star v).isHermitian
      exact hM.isHermitian.sub (hv.smul (IsSelfAdjoint.all t))
    have hxM : 0 < x ⬝ᵥ (M *ᵥ x) := by simpa using hM.dotProduct_mulVec_pos hx
    rw [hform]
    -- Cauchy–Schwarz in the inner product of `M`, applied to `x` and `M⁻¹ v`.
    have hCS : (v ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * q := by
      have h := hM.star_dotProduct_mulVec_mul_le x (M⁻¹ *ᵥ v)
      simp only [star_trivial, mulVec_mulVec, hMu, one_mulVec] at h
      rw [dotProduct_comm (M⁻¹ *ᵥ v) v, dotProduct_comm x v] at h
      simpa [sq] using h
    rcases le_or_gt t 0 with ht | ht
    · nlinarith [sq_nonneg (v ⬝ᵥ x)]
    · nlinarith

end PosDef

end Matrix
