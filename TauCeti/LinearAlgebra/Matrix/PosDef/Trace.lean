/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Trace normalization of positive definite matrices

Every positive definite matrix `G` on a nonempty finite index type over `ℝ` or `ℂ` has strictly
positive real trace, as does `G⁻¹`. Rescaling `G` by `√(Tr G⁻¹ / Tr G)` therefore produces a
positive definite scalar multiple `c • G` satisfying `(c • G).trace = (c • G)⁻¹.trace`. This is the
normalization that fixes the Woronowicz matrix in weighted Schur orthogonality.

If `X` and `Y` are invertible and `Y - X = δ I`, the resolvent identity reads
`X⁻¹ - Y⁻¹ = δ Y⁻¹ X⁻¹` (`Matrix.inv_sub_inv_of_sub_eq_smul_one`); multiplying by `K` and taking
traces gives `tr (X⁻¹ K) - tr (Y⁻¹ K) = δ tr (Y⁻¹ X⁻¹ K)`
(`Matrix.trace_inv_mul_sub_trace_inv_mul_of_sub_eq_smul_one`).

Over `ℝ`, shifting a positive definite matrix `X` by `δ I` with `δ > 0` strictly lowers the trace
of its inverse (`Matrix.PosDef.trace_inv_add_smul_one_lt`): `X⁻¹ - (X + δ I)⁻¹` is
`δ (X (X + δ I))⁻¹`, and `X (X + δ I) = X² + δ X` is positive definite. In eigenvalues this is
`∑ᵢ 1 / (λᵢ + δ) < ∑ᵢ 1 / λᵢ`.

A real positive semidefinite `P` defines the semi-inner product `(X, Y) ↦ tr (Xᴴ P Y)` on square
matrices, and its Cauchy–Schwarz inequality at `X = 1` reads `tr (P N)² ≤ tr P · tr (Nᴴ P N)`
(`Matrix.PosSemidef.sq_trace_mul_le`).

## References

* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, SMF,
  2013, Theorem 1.4.2.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **The resolvent identity for a scalar shift.** If `X` and `Y` are invertible and
`Y - X = δ I`, then `X⁻¹ - Y⁻¹ = δ Y⁻¹ X⁻¹`. -/
theorem inv_sub_inv_of_sub_eq_smul_one {X Y : Matrix n n R} {δ : R} (hX : IsUnit X)
    (hY : IsUnit Y) (h : Y - X = δ • 1) : X⁻¹ - Y⁻¹ = δ • (Y⁻¹ * X⁻¹) := by
  rw [← neg_sub, inv_sub_inv (iff_of_true hY hX), ← neg_sub Y X, h]
  simp

/-- The trace form of the resolvent identity: if `X` and `Y` are invertible and `Y - X = δ I`,
then `tr (X⁻¹ K) - tr (Y⁻¹ K) = δ tr (Y⁻¹ X⁻¹ K)` for every square matrix `K`. -/
theorem trace_inv_mul_sub_trace_inv_mul_of_sub_eq_smul_one {X Y : Matrix n n R} {δ : R}
    (hX : IsUnit X) (hY : IsUnit Y) (h : Y - X = δ • 1) (K : Matrix n n R) :
    (X⁻¹ * K).trace - (Y⁻¹ * K).trace = δ * (Y⁻¹ * X⁻¹ * K).trace := by
  rw [← trace_sub, ← Matrix.sub_mul, inv_sub_inv_of_sub_eq_smul_one hX hY h, Matrix.smul_mul,
    trace_smul, smul_eq_mul]

end Matrix

namespace Matrix.PosDef

/-- Every positive definite matrix on a nonempty finite index type over `ℝ` or `ℂ` can be rescaled
by a positive scalar `c` so that `(c • G).trace = (c • G)⁻¹.trace`. -/
theorem exists_pos_smul_trace_eq_inv_trace {K ι : Type*} [RCLike K] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {G : Matrix ι ι K} (hG : G.PosDef) :
    ∃ c : K, 0 < c ∧ (c • G).PosDef ∧ (c • G)⁻¹ = c⁻¹ • G⁻¹ ∧
      (c • G).trace = (c • G)⁻¹.trace := by
  obtain ⟨g, hg_pos, hg_eq⟩ := RCLike.pos_iff_exists_ofReal.mp hG.trace_pos
  obtain ⟨gi, hgi_pos, hgi_eq⟩ := RCLike.pos_iff_exists_ofReal.mp hG.inv.trace_pos
  set r : ℝ := Real.sqrt (gi / g)
  set c : K := (r : K) with hc_def
  have hr_pos : 0 < r := Real.sqrt_pos_of_pos (div_pos hgi_pos hg_pos)
  have hc_pos : 0 < c := RCLike.ofReal_pos.mpr hr_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hFt_inv : (c • G)⁻¹ = c⁻¹ • G⁻¹ := by
    simpa [Units.smul_def] using
      G.inv_smul' (Units.mk0 c hc_ne) ((isUnit_iff_isUnit_det _).mp hG.isUnit)
  have hG_smul : (c • G).PosDef := by
    rw [hc_def, ← RCLike.real_smul_eq_coe_smul]
    exact hG.smul hr_pos
  refine ⟨c, hc_pos, hG_smul, hFt_inv, ?_⟩
  have hsq_r : r * r * g = gi := (congrArg (· * g)
    (Real.mul_self_sqrt (div_nonneg hgi_pos.le hg_pos.le))).trans (div_mul_cancel₀ _ hg_pos.ne')
  have hsq : c * c * G.trace = G⁻¹.trace := by
    rw [← hg_eq, ← hgi_eq]
    simpa [c] using congrArg (fun x : ℝ ↦ (x : K)) hsq_r
  rw [hFt_inv, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← hsq,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

/-- Shifting a real positive definite matrix `X` by `δ I` with `δ > 0` strictly lowers the trace
of its inverse: `tr (X + δ I)⁻¹ < tr X⁻¹`. -/
theorem trace_inv_add_smul_one_lt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    (X + δ • 1)⁻¹.trace < X⁻¹.trace := by
  have hY : (X + δ • 1).PosDef := hX.add (PosDef.one.smul hδ)
  -- `X⁻¹ - (X + δ I)⁻¹ = δ (X (X + δ I))⁻¹`, and `X (X + δ I) = X² + δ X` is positive definite.
  have hdiff : X⁻¹ - (X + δ • 1)⁻¹ = δ • (X * (X + δ • 1))⁻¹ := by
    rw [inv_sub_inv_of_sub_eq_smul_one hX.isUnit hY.isUnit (add_sub_cancel_left X _), mul_inv_rev]
  have hprod : (X * (X + δ • 1)).PosDef := by
    rw [mul_add, Matrix.mul_smul, Matrix.mul_one, ← sq]
    exact ((hX.posSemidef.pow 2).posDef_iff_isUnit.mpr (hX.isUnit.pow 2)).add (hX.smul hδ)
  have hpos : 0 < (X⁻¹ - (X + δ • 1)⁻¹).trace := by
    rw [hdiff]
    exact (hprod.inv.smul hδ).trace_pos
  rw [trace_sub] at hpos
  linarith

end Matrix.PosDef

namespace Matrix.PosSemidef

/-- **Cauchy–Schwarz for the trace weighted by a positive semidefinite matrix.** For a real
positive semidefinite `P` and every real square matrix `N`, `tr (P N)² ≤ tr P · tr (Nᴴ P N)`. -/
theorem sq_trace_mul_le {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (N : Matrix n n ℝ) : (P * N).trace ^ 2 ≤ P.trace * (Nᴴ * P * N).trace := by
  classical
  let := P.toMatrixSeminormedAddCommGroup n hP
  let := P.toMatrixInnerProductSpace n hP
  -- Cauchy–Schwarz for the inner product `⟪X, Y⟫ = tr (Y P Xᴴ)` at `X = 1` and `Y = Nᴴ`.
  have h := real_inner_mul_inner_self_le (1 : Matrix n n ℝ) Nᴴ
  change (Nᴴ * P * 1ᴴ).trace * (Nᴴ * P * 1ᴴ).trace ≤
    (1 * P * 1ᴴ).trace * (Nᴴ * P * Nᴴᴴ).trace at h
  have hcomm : (Nᴴ * P).trace = (P * N).trace := by
    rw [← star_trivial (Nᴴ * P).trace, ← trace_conjTranspose, conjTranspose_mul,
      hP.isHermitian.eq, conjTranspose_conjTranspose]
  rwa [conjTranspose_one, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul,
    conjTranspose_conjTranspose, hcomm, ← sq] at h

end Matrix.PosSemidef
