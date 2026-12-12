/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

import TauCeti.Analysis.Calculus.FDeriv.Antilipschitz
import TauCeti.Analysis.Matrix.DeterminantBound

/-!
# Gradient lower bounds for holomorphic phases

This file collects the consequences of the quantitative nondegeneracy hypothesis of the
holomorphic stationary-phase theorem `TauCeti.stationaryPhase_leadingTerm` (proved in
`TauCeti.Analysis.Fourier.StationaryPhase.LeadingTerm`). There the phase is a holomorphic `g` on
`ℂⁿ` with a critical point `x₀` whose complex gradient satisfies the linear lower bound
`‖x - x₀‖ ≤ Λ * ‖∇g x‖` near `x₀`.

* `TauCeti.norm_le_mul_norm_fderiv_re_of_norm_le_gradient`: the lower bound transfers, with loss
  `2 / ‖c‖`, to the real derivative of the real part of `c * g` for any `c ≠ 0`. Away from `x₀`
  this makes the imaginary part of the phase nonstationary, which is the hypothesis of the
  integration-by-parts estimate of `TauCeti.Analysis.Fourier.StationaryPhase.AwayFromCritical`.
* `TauCeti.det_hessian_ne_zero_and_norm_inv_le_of_norm_le_gradient`: at the critical point the
  same bound makes the complex Hessian `H` nondegenerate, with `‖(det H)⁻¹‖ ≤ n! * Λ ^ n`. This is
  the nondegeneracy in the statement of the leading term, and the uniform lower bound on
  `‖det H‖` keeps the quadratic normalization of the phase in a compact family of matrices.

The general inputs are that a lower bound on increments passes to the derivative
(`HasFDerivAt.norm_le_mul_norm_apply_of_eventually`) and the factorial bound for the
determinant of an operator bounded below
(`ContinuousLinearMap.det_ne_zero_and_norm_inv_det_le_of_norm_le_mul_norm`).
-/

public section

open Filter Topology
open Metric

namespace TauCeti

private theorem neg_gradient_bound_vanishes {n : ℕ} {x x₀ : Fin n → ℂ} {Λ : ℝ}
    (hΛ : Λ < 0) (D : (Fin n → ℂ) →L[ℂ] ℂ)
    (hgrad : ‖x - x₀‖ ≤ Λ * ‖fun k : Fin n ↦ D (Pi.single k 1)‖) :
    ‖x - x₀‖ = 0 ∧ D = 0 := by
  have hGzero : ‖fun k : Fin n ↦ D (Pi.single k 1)‖ = 0 := by
    by_contra hG
    have hGpos : 0 < ‖fun k : Fin n ↦ D (Pi.single k 1)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG)
    have hneg : Λ * ‖fun k : Fin n ↦ D (Pi.single k 1)‖ < 0 :=
      mul_neg_of_neg_of_pos hΛ hGpos
    linarith [norm_nonneg (x - x₀), hgrad]
  have hdist : ‖x - x₀‖ = 0 := by
    have h := hgrad
    rw [hGzero, mul_zero] at h
    exact le_antisymm h (norm_nonneg _)
  have hcoords : (fun k : Fin n ↦ D (Pi.single k 1)) = 0 := norm_eq_zero.mp hGzero
  have hcoordzero (k : Fin n) : D (Pi.single k 1) = 0 := by
    have h := congrFun hcoords k
    simpa using h
  have hD : D = 0 := by
    ext y
    have hy : y = ∑ k : Fin n, y k • Pi.single k (1 : ℂ) := by
      ext j
      simp [Pi.single_apply]
    rw [hy, map_sum]
    simp [hcoordzero]
  exact ⟨hdist, hD⟩

/-- A lower bound on the complex gradient transfers to the real part of any rotation
of the phase, with a loss depending only on the modulus of the multiplier. -/
theorem norm_le_mul_norm_fderiv_re_of_norm_le_gradient {n : ℕ}
    {g : (Fin n → ℂ) → ℂ} {x x₀ : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hg : DifferentiableAt ℂ g x) {Λ : ℝ}
    (hgrad : ‖x - x₀‖ ≤ Λ * ‖fun k : Fin n ↦ fderiv ℂ g x (Pi.single k 1)‖) :
    ‖x - x₀‖ ≤ (2 * Λ / ‖c‖) *
      ‖fderiv ℝ (fun y ↦ (c * g y).re) x‖ := by
  let D := fderiv ℂ g x
  let A := fderiv ℝ (fun y ↦ (c * g y).re) x
  have hA (v : Fin n → ℂ) : A v = (c * D v).re := by
    have h := ((hg.hasFDerivAt.const_smul c).restrictScalars ℝ)
    -- The derivative of `re ∘ (c • g)` is `re ∘ (c • D)`, which agrees with `A` pointwise.
    rw [show A = _ from (Complex.reCLM.hasFDerivAt.comp x h).fderiv]
    rfl
  have hpos := norm_pos_iff.mpr hc
  have hcoord : ‖fun k : Fin n ↦ D (Pi.single k 1)‖ ≤ 2 * ‖A‖ / ‖c‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    let v : Fin n → ℂ := Pi.single k 1
    have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
    have hre : |(c * D v).re| ≤ ‖A‖ := by
      simpa only [← hA, Real.norm_eq_abs, hv, mul_one] using A.le_opNorm v
    have him : |(c * D v).im| ≤ ‖A‖ := by
      have hI : A (Complex.I • v) = -(c * D v).im := by
        rw [hA, map_smul, smul_eq_mul, mul_left_comm, Complex.I_mul_re]
      simpa only [Real.norm_eq_abs, norm_smul, Complex.norm_I, hv, mul_one, hI, abs_neg]
        using A.le_opNorm (Complex.I • v)
    apply (le_div_iff₀ hpos).mpr
    calc
      ‖D v‖ * ‖c‖ = ‖c * D v‖ := by rw [norm_mul, mul_comm]
      _ ≤ |(c * D v).re| + |(c * D v).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * ‖A‖ := by linarith
  by_cases hΛ : 0 ≤ Λ
  · exact hgrad.trans ((mul_le_mul_of_nonneg_left hcoord hΛ).trans_eq (by ring))
  · obtain ⟨hdist, hD⟩ := neg_gradient_bound_vanishes (lt_of_not_ge hΛ) D hgrad
    have hAzero : A = 0 := by
      ext v
      rw [hA, hD]
      simp
    rw [hdist]
    -- `A` is the local name of the real derivative in the goal.
    change 0 ≤ (2 * Λ / ‖c‖) * ‖A‖
    rw [hAzero]
    simp

/-- A linear lower bound on the complex gradient near a critical point makes the Hessian
nondegenerate and bounds the reciprocal of its determinant: if `g` is analytic at `x₀`,
`fderiv ℂ g x₀ = 0` and `‖x - x₀‖ ≤ Λ * ‖∇g x‖` for all `x` near `x₀`, then the Hessian `H` of
`g` at `x₀` has `det H ≠ 0` and `‖(det H)⁻¹‖ ≤ n! * Λ ^ n`. -/
theorem det_hessian_ne_zero_and_norm_inv_le_of_norm_le_gradient {n : ℕ} {x₀ : Fin n → ℂ}
    {g : (Fin n → ℂ) → ℂ} {Λ : ℝ} (hg : AnalyticAt ℂ g x₀) (hcrit : fderiv ℂ g x₀ = 0)
    (hbound : ∀ᶠ x in 𝓝 x₀,
      ‖x - x₀‖ ≤ Λ * ‖fun k : Fin n ↦ fderiv ℂ g x (Pi.single k 1)‖) :
    let H := Matrix.of fun i j : Fin n ↦
      iteratedFDeriv ℂ 2 g x₀ ![Pi.single i 1, Pi.single j 1]
    H.det ≠ 0 ∧ ‖H.det⁻¹‖ ≤ n.factorial * Λ ^ n := by
  let grad (x : Fin n → ℂ) (i : Fin n) := fderiv ℂ g x (Pi.single i 1)
  let D := fderiv ℂ (fderiv ℂ g) x₀
  let L := ContinuousLinearMap.pi fun i : Fin n ↦
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).comp D
  have hD : HasFDerivAt (fderiv ℂ g) D x₀ := hg.fderiv.differentiableAt.hasFDerivAt
  have hgrad : HasFDerivAt grad L x₀ := by
    apply hasFDerivAt_pi.2
    intro i
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).hasFDerivAt.comp x₀ hD
  have hz : grad x₀ = 0 := by
    ext i
    simp [grad, hcrit]
  have hlower := hgrad.norm_le_mul_norm_apply_of_eventually
    (by simpa [hz] using hbound)
  have hmat : (Matrix.of fun i j : Fin n ↦
      iteratedFDeriv ℂ 2 g x₀ ![Pi.single i 1, Pi.single j 1]) =
      (LinearMap.toMatrix' L.toLinearMap).transpose := by
    ext i j
    simp [L, D, LinearMap.toMatrix'_apply, iteratedFDeriv_two_apply]
  dsimp only
  rw [hmat, Matrix.det_transpose, LinearMap.det_toMatrix']
  exact L.det_ne_zero_and_norm_inv_det_le_of_norm_le_mul_norm hlower

end TauCeti
