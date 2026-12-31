/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DiagonalScaling
public import TauCeti.NumericalAnalysis.BackwardError.Cholesky.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Demmel's failure criterion for Cholesky factorization

Let `A` be a real symmetric matrix and `H = D⁻¹ A D⁻¹`, `D = diag(A)^{1/2}`, its unit diagonal
scaling (`Matrix.unitDiagonalScaling`). Cholesky factorization in floating-point arithmetic, with
the inner sums in any order (`TauCeti.IsRoundedCholesky`), cannot run to completion when `H` is
sufficiently far from positive definite: if `(n + 1) u < 1/2` and some `v ≠ 0` has
`vᵀ H v ≤ -n γ_(n+1) / (1 - γ_(n+1)) · vᵀ v`, that is `λ_min(H) ≤ -n γ_(n+1) / (1 - γ_(n+1))`,
then no computed factor exists (`TauCeti.not_isRoundedCholesky_of_scaling`).

The criterion is the contrapositive of a lower bound on the quadratic form of `H` that every
completed run implies (`TauCeti.IsRoundedCholesky.lt_dotProduct_unitDiagonalScaling_mulVec`). A
completed factor `R̂` has positive diagonal, so `R̂ᵀ R̂` is positive definite; the residual
`E = R̂ᵀ R̂ - A` satisfies `|E| ≤ γ_(n+1) |R̂ᵀ| |R̂|` (`TauCeti.IsRoundedCholesky.abs_residual_le`),
and the columns of `R̂` satisfy `(1 - γ_(n+1)) ∑ₚ r̂ₚⱼ² ≤ aⱼⱼ`
(`TauCeti.IsRoundedCholeskyUpTo.one_sub_roundingGamma_mul_sum_sq_le`). With `w = D⁻¹ v`, the
quadratic form of a matrix bounded entrywise by `γ |R̂ᵀ| |R̂|` is controlled by these column sizes
through the Cauchy–Schwarz inequality
(`Matrix.abs_dotProduct_mulVec_le_of_abs_le_mul_map_abs`), which gives
`|wᵀ E w| ≤ n γ_(n+1) / (1 - γ_(n+1)) · vᵀ v`, and so
`vᵀ H v = wᵀ A w = ‖R̂ w‖² - wᵀ E w > -n γ_(n+1) / (1 - γ_(n+1)) · vᵀ v` for `v ≠ 0`.

The diagonal of `A` need not be assumed positive: the positive square-root arguments of a
completed run force `aⱼⱼ > 0` (`TauCeti.IsRoundedCholeskyUpTo.apply_self_pos`). The hypothesis
`(n + 1) u < 1/2`, that is `γ_(n+1) < 1`, makes the threshold positive; without it the criterion
would claim, for instance, that Cholesky factorization of the identity fails.

## Main results

* `TauCeti.IsRoundedCholesky.lt_dotProduct_unitDiagonalScaling_mulVec`: a completed run gives
  `-n γ_(n+1) / (1 - γ_(n+1)) · vᵀ v < vᵀ H v` for every `v ≠ 0`.
* `TauCeti.not_isRoundedCholesky_of_scaling`: **Demmel's failure criterion**.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 10.7, p. 208, due to Demmel. The source assumes `A` positive definite, under which the
  failure clause is vacuous; here `A` is only symmetric.
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {rnd : ℝ → ℝ} {u : ℝ} {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ}

/-- A completed computed Cholesky factor of a symmetric `A`, for `(n + 1) u < 1/2`, bounds the
quadratic form of the unit diagonal scaling `H` of `A` from below:
`-n γ_(n+1) / (1 - γ_(n+1)) · vᵀ v < vᵀ H v` for every `v ≠ 0`. -/
theorem IsRoundedCholesky.lt_dotProduct_unitDiagonalScaling_mulVec
    (h : IsRoundedCholesky rnd u A R) (hA : A.IsSymm) (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    -(n * roundingGamma u (n + 1) / (1 - roundingGamma u (n + 1))) * (v ⬝ᵥ v) <
      v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v) := by
  obtain ⟨hT, hrun⟩ := isRoundedCholesky_iff.mp h
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact hv (Subsingleton.elim v 0)
  have hu : 0 ≤ u := by
    obtain ⟨s, -, -, herr⟩ := (isRoundedCholeskyUpTo_iff.mp hrun).2 ⟨0, hn0⟩ hn0
    exact herr.nonneg
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (k := n + 1) (by omega) (by linarith)
  have hγ₁ := roundingGamma_lt_one hn
  set γ := roundingGamma u (n + 1)
  have hγ₀ : 0 ≤ γ := roundingGamma_nonneg hu (by linarith)
  have hAd (j : Fin n) : 0 < A j j :=
    hrun.apply_self_pos (by push_cast at hn; linarith) j.isLt
  -- the columns of `R̂` are controlled by the diagonal of `A`
  have hcol (j : Fin n) : ∑ p, R p j ^ 2 ≤ (1 - γ)⁻¹ * A j j := by
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith), mul_comm]
    exact hrun.one_sub_roundingGamma_mul_sum_sq_le (by linarith) (fun _ hp ↦ hT hp) j.isLt
  -- `vᵀ H v = wᵀ A w` with `w = D⁻¹ v`
  set w : Fin n → ℝ := fun i ↦ v i / Real.sqrt (A i i)
  rw [A.dotProduct_unitDiagonalScaling_mulVec fun i ↦ (hAd i).le]
  have hS : ∑ i, A i i * w i ^ 2 = v ⬝ᵥ v := by
    simp only [w, dotProduct, div_pow, Real.sq_sqrt (hAd _).le]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(hAd i).ne']
  have hw : w ≠ 0 := fun hw ↦ hv (funext fun i ↦ by
    simpa [w, Real.sqrt_eq_zero (hAd i).le, (hAd i).ne'] using congrFun hw i)
  -- `R̂` is nonsingular, so `wᵀ R̂ᵀ R̂ w > 0`
  have hdet : R.det ≠ 0 := hT.det_ne_zero_iff.mpr fun j ↦ (hrun.diag_pos hu1 j.isLt).ne'
  have hRR : 0 < w ⬝ᵥ ((Rᵀ * R) *ᵥ w) := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (PosDef.conjTranspose_mul_self R (mulVec_injective_of_det_ne_zero hdet)).dotProduct_mulVec_pos
        hw
  -- the residual `E = R̂ᵀ R̂ - A`, with `wᵀ A w = wᵀ R̂ᵀ R̂ w - wᵀ E w`
  have hres (i j : Fin n) : |(Rᵀ * R - A) i j| ≤ γ * (Rᵀ.map abs * R.map abs) i j := by
    rw [Matrix.sub_apply]
    exact h.abs_residual_le hA (by linarith) i j
  have hE : |w ⬝ᵥ ((Rᵀ * R - A) *ᵥ w)| ≤ n * γ / (1 - γ) * (v ⬝ᵥ v) :=
    (abs_dotProduct_mulVec_le_of_abs_le_mul_map_abs hγ₀ hres hcol w).trans_eq <| by
      rw [Fintype.card_fin, ← hS, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  have hsplit : w ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ ((Rᵀ * R) *ᵥ w) - w ⬝ᵥ ((Rᵀ * R - A) *ᵥ w) := by
    rw [sub_mulVec, dotProduct_sub]
    ring
  rw [hsplit]
  linarith [le_abs_self (w ⬝ᵥ ((Rᵀ * R - A) *ᵥ w))]

/-- **Demmel's failure criterion for Cholesky factorization.** Let `A` be symmetric and
`(n + 1) u < 1/2`. If the unit diagonal scaling `H` of `A` has a vector `v ≠ 0` with
`vᵀ H v ≤ -n γ_(n+1) / (1 - γ_(n+1)) · vᵀ v`, that is `λ_min(H) ≤ -n γ_(n+1) / (1 - γ_(n+1))`,
then Cholesky factorization of `A` in floating-point arithmetic does not run to completion, for
any rounding function satisfying the standard model and any order of the inner sums. -/
theorem not_isRoundedCholesky_of_scaling (hA : A.IsSymm) (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2)
    (hH : ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v) ≤
      -(n * roundingGamma u (n + 1) / (1 - roundingGamma u (n + 1))) * (v ⬝ᵥ v)) :
    ¬ ∃ R, IsRoundedCholesky rnd u A R := by
  rintro ⟨R, h⟩
  obtain ⟨v, hv, hle⟩ := hH
  exact (h.lt_dotProduct_unitDiagonalScaling_mulVec hA hn hv).not_ge hle

end TauCeti
