/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Trace
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# The quadratic form of a positive operator from its determinant and trace

A positive operator whose determinant is bounded below and whose trace is bounded above is
uniformly elliptic: its smallest eigenvalue is at least `det A / (tr A) ^ (n - 1)`, because the
other `n - 1` eigenvalues are at most the trace. This file states that bound for the quadratic form
of `A`, and transports it through a linear change of variables `L`: if the operator
`(L⁻¹)† A L⁻¹`, which is `A` read in the coordinates `L`, has a large determinant and a small
trace, then `‖A‖` is at least a multiple of `‖L‖²`.

## Main declarations

* `LinearMap.IsPositive.re_det_mul_norm_sq_le`:
  `det A * ‖x‖² ≤ ⟪A x, x⟫ * (tr A) ^ (n - 1)`.
* `ContinuousLinearMap.IsPositive.det_mul_norm_sq_le_of_continuousLinearEquiv`:
  `det A * ‖L‖² ≤ (det L)² * (‖A‖ * (∑ i, ⟪A (L⁻¹ eᵢ), L⁻¹ eᵢ⟫) ^ (n - 1))` for an orthonormal
  basis `e`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, §7.8.
-/

public section

open Module RCLike
open scoped InnerProductSpace

/-- **The quadratic form of a positive operator is bounded below by its determinant and trace.** On
an inner product space of finite dimension `n` over `ℝ` or `ℂ`, a positive operator `A` satisfies
`re (det A) * ‖x‖² ≤ re ⟪A x, x⟫ * (re (tr A)) ^ (n - 1)` for every `x`. -/
theorem LinearMap.IsPositive.re_det_mul_norm_sq_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : E →ₗ[𝕜] E} (hA : A.IsPositive) (x : E) :
    re A.det * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫_𝕜 * re (LinearMap.trace 𝕜 E A) ^ (finrank 𝕜 E - 1) := by
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with h0 | h0
  · have := finrank_zero_iff.1 h0
    simp [Subsingleton.elim x 0]
  let ev := hA.isSymmetric.eigenvalues rfl
  have hev (i) : 0 ≤ ev i := hA.nonneg_eigenvalues rfl i
  have hsum : re (LinearMap.trace 𝕜 E A) = ∑ i, ev i :=
    hA.isSymmetric.re_trace_eq_sum_eigenvalues rfl
  have hdet : re A.det = ∏ i, ev i := by
    rw [hA.isSymmetric.det_eq_prod_eigenvalues rfl, ← ofReal_prod, ofReal_re]
  let k : Fin (finrank 𝕜 E) := ⟨finrank 𝕜 E - 1, by omega⟩
  -- The eigenvalues other than the smallest are at most the trace.
  have hothers : ∏ i ∈ Finset.univ.erase k, ev i ≤
      re (LinearMap.trace 𝕜 E A) ^ (finrank 𝕜 E - 1) := by
    refine (Finset.prod_le_prod₀ (fun i _ => hev i) fun i _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin])
    exact hsum ▸ Finset.single_le_sum (fun j _ => hev j) (Finset.mem_univ i)
  have hsmall : ev k * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫_𝕜 :=
    hA.isSymmetric.eigenvalues_last_mul_norm_sq_le_re_inner_apply_self rfl h0 x
  calc re A.det * ‖x‖ ^ 2 = ev k * ‖x‖ ^ 2 * ∏ i ∈ Finset.univ.erase k, ev i := by
        rw [hdet, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        ring
    _ ≤ re ⟪A x, x⟫_𝕜 * re (LinearMap.trace 𝕜 E A) ^ (finrank 𝕜 E - 1) :=
        mul_le_mul hsmall hothers (Finset.prod_nonneg fun i _ => hev i)
          (hA.re_inner_nonneg_left x)

/-- **The norm of a positive operator from its determinant and trace in other coordinates.** Let
`A` be a positive operator on a real inner product space of finite dimension `n`, let `L` be an
invertible linear map and `b` an orthonormal basis. The operator `(L⁻¹)† A L⁻¹` has determinant
`det A / (det L)²` and trace `∑ i, ⟪A (L⁻¹ bᵢ), L⁻¹ bᵢ⟫`, and
`det A * ‖L‖² ≤ (det L)² * (‖A‖ * (∑ i, ⟪A (L⁻¹ bᵢ), L⁻¹ bᵢ⟫) ^ (n - 1))`. -/
theorem ContinuousLinearMap.IsPositive.det_mul_norm_sq_le_of_continuousLinearEquiv {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {A : E →L[ℝ] E} (hA : A.IsPositive) (L : E ≃L[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    A.det * ‖(L : E →L[ℝ] E)‖ ^ 2 ≤ (L : E →L[ℝ] E).det ^ 2 *
      (‖A‖ * (∑ i, ⟪A (L.symm (b i)), L.symm (b i)⟫_ℝ) ^ (finrank ℝ E - 1)) := by
  set M : E →ₗ[ℝ] E := ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E)
  set S := ∑ i, ⟪A (L.symm (b i)), L.symm (b i)⟫_ℝ
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hA.inner_nonneg_left _
  set B : E →ₗ[ℝ] E := M.adjoint ∘ₗ (A : E →ₗ[ℝ] E) ∘ₗ M
  have hB : B.IsPositive := hA.toLinearMap.adjoint_conj M
  have hBinner (y : E) : ⟪B y, y⟫_ℝ = ⟪A (L.symm y), L.symm y⟫_ℝ := by
    simp [B, M, LinearMap.adjoint_inner_left]
  have hBtrace : LinearMap.trace ℝ E B = S := by
    rw [LinearMap.trace_eq_sum_inner B b]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, hBinner]
  have hLdet : (L : E →L[ℝ] E).det * LinearMap.det M = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_comp]
    convert LinearMap.det_id (A := ℝ) (M := E)
    ext y
    simp [M]
  have hBdet : (L : E →L[ℝ] E).det ^ 2 * LinearMap.det B = A.det := by
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_adjoint, star_trivial]
    calc _ = ((L : E →L[ℝ] E).det * LinearMap.det M) ^ 2 * LinearMap.det (A : E →ₗ[ℝ] E) := by ring
      _ = A.det := by rw [hLdet]; simp [ContinuousLinearMap.det]
  set R := (L : E →L[ℝ] E).det ^ 2 * (‖A‖ * S ^ (finrank ℝ E - 1))
  have hR : 0 ≤ R := by positivity
  have hAdet : 0 ≤ A.det := LinearMap.IsPositive.det_nonneg hA.toLinearMap
  have hpoint (x : E) : A.det * ‖L x‖ ^ 2 ≤ R * ‖x‖ ^ 2 := by
    have h := hB.re_det_mul_norm_sq_le (L x)
    simp only [re_to_real, hBinner, hBtrace, L.symm_apply_apply] at h
    have hAx : ⟪A x, x⟫_ℝ ≤ ‖A‖ * ‖x‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by nlinarith [A.le_opNorm x, norm_nonneg x])
    calc A.det * ‖L x‖ ^ 2
        = (L : E →L[ℝ] E).det ^ 2 * (LinearMap.det B * ‖L x‖ ^ 2) := by rw [← hBdet]; ring
      _ ≤ (L : E →L[ℝ] E).det ^ 2 * (‖A‖ * ‖x‖ ^ 2 * S ^ (finrank ℝ E - 1)) := by
          gcongr ?_ * ?_
          exact h.trans (by gcongr)
      _ = R * ‖x‖ ^ 2 := by ring
  rcases hAdet.eq_or_lt with h0 | h0
  · rwa [← h0, zero_mul]
  have hnorm : ‖(L : E →L[ℝ] E)‖ ≤ Real.sqrt (R / A.det) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => by
      rw [ContinuousLinearEquiv.coe_coe, ← Real.sqrt_sq (norm_nonneg x),
        ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm]
      exact hpoint x
  calc A.det * ‖(L : E →L[ℝ] E)‖ ^ 2 ≤ A.det * (Real.sqrt (R / A.det)) ^ 2 := by gcongr
    _ = R := by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ h0.ne']
