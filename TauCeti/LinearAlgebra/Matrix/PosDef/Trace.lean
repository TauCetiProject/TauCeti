/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Trace normalization of positive definite matrices

Every positive definite matrix `G` on a nonempty finite index type over `ℝ` or `ℂ` has strictly
positive real trace, as does `G⁻¹`. Rescaling `G` by `√(Tr G⁻¹ / Tr G)` therefore produces a
positive definite scalar multiple `c • G` satisfying `(c • G).trace = (c • G)⁻¹.trace`. This is the
normalization that fixes the Woronowicz matrix in weighted Schur orthogonality.

Over `ℝ`, shifting a positive definite matrix `X` by `δ I` with `δ > 0` strictly lowers the trace
of its inverse (`Matrix.PosDef.trace_inv_add_smul_one_lt`): `X⁻¹ - (X + δ I)⁻¹` is
`δ ((X + δ I) X)⁻¹`, and `(X + δ I) X = X² + δ X` is positive definite. In eigenvalues this is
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
  -- `X⁻¹ - (X + δ I)⁻¹ = δ ((X + δ I) X)⁻¹`, and `(X + δ I) X = X² + δ X` is positive definite.
  have hdiff : X⁻¹ - (X + δ • 1)⁻¹ = δ • ((X + δ • 1) * X)⁻¹ := by
    rw [inv_sub_inv (iff_of_true hX.isUnit hY.isUnit)]
    simp [mul_inv_rev]
  have hprod : ((X + δ • 1) * X).PosDef := by
    rw [add_mul, Matrix.smul_mul, Matrix.one_mul, ← sq]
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
  have hcomm : (Nᴴ * P).trace = (P * N).trace := by
    have h : (Nᴴ * P)ᴴ = P * N := by
      rw [conjTranspose_mul, hP.isHermitian.eq, conjTranspose_conjTranspose]
    rw [← h, trace_conjTranspose, star_trivial]
  -- `tr ((1 + s N)ᴴ P (1 + s N))` is a nonnegative quadratic in `s`; its discriminant is `≤ 0`.
  have hq : ∀ s : ℝ, 0 ≤ (Nᴴ * P * N).trace * (s * s) + 2 * (P * N).trace * s + P.trace := by
    intro s
    have h := (hP.conjTranspose_mul_mul_same (1 + s • N)).trace_nonneg
    have hexp : (1 + s • N)ᴴ * P * (1 + s • N) =
        P + s • (Nᴴ * P) + s • (P * N) + (s * s) • (Nᴴ * P * N) := by
      simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
        Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul]
      rw [smul_add, smul_smul]
      abel
    rw [hexp] at h
    simp only [trace_add, trace_smul, smul_eq_mul, hcomm] at h
    linarith
  have h := discrim_le_zero hq
  rw [discrim] at h
  nlinarith

end Matrix.PosSemidef
