/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Rank-one updates and downdates of positive definite matrices

For a real positive definite matrix `M`, the rank-one downdate `M - t v vᵀ` stays positive
definite exactly when `t vᵀ M⁻¹ v < 1` (`Matrix.PosDef.sub_smul_vecMulVec_iff`). The proof of
positivity is the Cauchy–Schwarz inequality `(vᵀ x)² ≤ (vᵀ M⁻¹ v)(xᵀ M x)` in the inner product
defined by `M`; for the converse, the downdate is not positive on `M⁻¹ v`. Read with `-t`, the
same criterion says that the update `M + t v vᵀ` is positive definite exactly when
`0 < 1 + t vᵀ M⁻¹ v` (`Matrix.PosDef.add_smul_vecMulVec_iff`), so in particular for every `t ≥ 0`.
Then `Matrix.inv_add_smul_vecMulVec_mulVec` solves `(M + t v vᵀ) x = v` by the multiple
`M⁻¹ v / (1 + t vᵀ M⁻¹ v)` of `M⁻¹ v`; this is how a total scatter matrix `S_W + t δ δᵀ` is
inverted on the difference `δ` of two class means in Fisher's linear discriminant.

Together with the trace form of the Sherman–Morrison formula,
`Matrix.trace_inv_sub_smul_vecMulVec`, this controls how the trace of the inverse of a positive
definite matrix moves under a rank-one change, as in the barrier potential argument of Batson,
Spielman and Srivastava.

## References

* J. Batson, D. A. Spielman, N. Srivastava, *Twice-Ramanujan sparsifiers*, SIAM J. Comput. 41
  (2012), 1704–1721, proofs of Lemmas 3.3 and 3.4.
-/

public section

namespace Matrix.PosDef

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}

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

/-- **Rank-one updates of a positive definite matrix.** For a real positive definite `M`, the
matrix `M + t v vᵀ` is positive definite exactly when `0 < 1 + t vᵀ M⁻¹ v`. In particular it is
positive definite for every `t ≥ 0`. -/
theorem add_smul_vecMulVec_iff (hM : M.PosDef) (t : ℝ) (v : n → ℝ) :
    (M + t • vecMulVec v v).PosDef ↔ 0 < 1 + t * (v ⬝ᵥ (M⁻¹ *ᵥ v)) := by
  rw [← sub_neg_eq_add, ← neg_smul, hM.sub_smul_vecMulVec_iff, neg_mul]
  constructor <;> intro h <;> linarith

end Matrix.PosDef
