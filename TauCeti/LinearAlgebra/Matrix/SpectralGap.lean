/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!

# Quadratic-form decay under power iteration for a real symmetric matrix

## i. Overview

For a real symmetric matrix `T : Matrix (Fin n) (Fin n) ℝ` with eigenvalues `μ_j` and orthonormal
eigenvector basis `hT.eigenvectorBasis`, writing
`c_j = ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖`, the quadratic form of the power iterate
`Tᵏ` expands as `x ⬝ᵥ Tᵏ x = ∑_j μ_jᵏ c_j²`.
If a distinguished eigen-index `i₀` is separated from the remaining spectrum,
`0 ≤ μ_j ≤ λ₁ < μ_{i₀}` for `j ≠ i₀`, then the orthogonal remainder
`x ⬝ᵥ Tᵏ x - μ_{i₀}ᵏ c_{i₀}²` lies in `[0, λ₁ᵏ (x ⬝ᵥ x - c_{i₀}²)]` and, relative to `μ_{i₀}ᵏ`,
is bounded by `exp (-Δ k) (x ⬝ᵥ x) = (λ₁ / μ_{i₀})ᵏ (x ⬝ᵥ x)` with `Δ = log (μ_{i₀} / λ₁)`.
This is the quadratic-form companion to the orthonormal-eigenbasis power-iteration bound in
`TauCetiRoadmap/EigenvalueIterations` §2.1.

## ii. Key results

- `SpectralGap.connected_bounds` : `0 ≤ x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}² ≤ λ₁ᵏ (x ⬝ x - c_{i₀}²)`.
- `SpectralGap.connected_le_exp` : `(x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}²) / μ_{i₀}ᵏ ≤ exp (-Δ k) (x ⬝ x)`.

-/

public section

open Matrix Finset

namespace SpectralGap

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}

private lemma dotProduct_pow_mulVec_eq (hT : T.IsHermitian) (m : ℕ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((T ^ m) *ᵥ x) =
      ∑ j, hT.eigenvalues j ^ m * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2 := by
  have h := hT.integral_pow_vectorSpectralMeasure x m
  rw [hT.integral_vectorSpectralMeasure] at h
  simpa [mul_comm] using h.symm

/-- **The orthogonal remainder lies between `0` and `λ₁ᵏ ‖x_⊥‖²`**: if every eigenvalue other than
the distinguished index `i₀` lies in `[0, λ₁]`, then
`0 ≤ x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}² ≤ λ₁ᵏ (x ⬝ x - c_{i₀}²)`. -/
theorem connected_bounds (hT : T.IsHermitian) (i0 : Fin n) {l1 : ℝ}
    (hlow : ∀ j, j ≠ i0 → 0 ≤ hT.eigenvalues j ∧ hT.eigenvalues j ≤ l1) (k : ℕ)
    (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ∧
      x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ≤
        l1 ^ k * (x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) := by
  constructor
  · rw [dotProduct_pow_mulVec_eq hT k x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      add_sub_cancel_left]
    exact sum_nonneg fun j hj ↦
      mul_nonneg (pow_nonneg (hlow j (Finset.ne_of_mem_erase hj)).1 _) (sq_nonneg _)
  · rw [dotProduct_pow_mulVec_eq hT k x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      add_sub_cancel_left]
    have hpar : x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 =
        ∑ j ∈ univ.erase i0, ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2 := by
      have h0 := dotProduct_pow_mulVec_eq hT 0 x
      simp only [pow_zero, one_mul, Matrix.one_mulVec] at h0
      rw [h0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      ring
    rw [hpar, Finset.mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have h := hlow j (Finset.ne_of_mem_erase hj)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 k) (sq_nonneg _)

/-- **Exponential decay of the orthogonal remainder under power iteration**: with
`0 < λ₁ < μ_{i₀}` and `Δ = log (μ_{i₀} / λ₁)`, the remainder of `x ⬝ Tᵏ x` after removing the `i₀`
mode, relative to `μ_{i₀}ᵏ`, is at most `exp (-Δ k) (x ⬝ x) = (λ₁ / μ_{i₀})ᵏ (x ⬝ x)`. -/
theorem connected_le_exp (hT : T.IsHermitian) (i0 : Fin n) {l1 : ℝ} (hl1 : 0 < l1)
    (hgap : l1 < hT.eigenvalues i0)
    (hlow : ∀ j, j ≠ i0 → 0 ≤ hT.eigenvalues j ∧ hT.eigenvalues j ≤ l1) (k : ℕ)
    (x : Fin n → ℝ) :
    (x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) /
        hT.eigenvalues i0 ^ k ≤
      Real.exp (-(Real.log (hT.eigenvalues i0 / l1) * k)) * (x ⬝ᵥ x) := by
  have hμ : 0 < hT.eigenvalues i0 := hl1.trans hgap
  have h := (connected_bounds hT i0 hlow k x).2
  have hxx : x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ≤ x ⬝ᵥ x := by
    nlinarith [sq_nonneg ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖]
  have hpow : 0 < hT.eigenvalues i0 ^ k := pow_pos hμ k
  rw [div_le_iff₀ hpow]
  have hexp : Real.exp (-(Real.log (hT.eigenvalues i0 / l1) * k)) =
      (l1 / hT.eigenvalues i0) ^ k := by
    have h' : -(Real.log (hT.eigenvalues i0 / l1) * k) =
        (k : ℝ) * Real.log (l1 / hT.eigenvalues i0) := by
      rw [Real.log_div hl1.ne' hμ.ne', Real.log_div hμ.ne' hl1.ne']
      ring
    rw [h', Real.exp_natCast_mul, Real.exp_log (div_pos hl1 hμ)]
  rw [hexp]
  calc _ ≤ l1 ^ k * (x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) := h
    _ ≤ l1 ^ k * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hxx (pow_nonneg hl1.le _)
    _ = (l1 / hT.eigenvalues i0) ^ k * (x ⬝ᵥ x) * hT.eigenvalues i0 ^ k := by
        rw [div_pow]; field_simp

end SpectralGap
