/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum

/-!

# A spectral gap gives exponential decay of the connected correlation

## i. Overview

For a real symmetric matrix `T` (a transfer matrix) with eigenvalues `μ_j` and eigen-coordinates
`c_j = ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖`, `x ⬝ Tᵏ x = ∑_j μ_jᵏ c_j²`.
If the vacuum `i₀` is separated from the rest with `0 ≤ μ_j ≤ λ₁` for `j ≠ i₀`, then the
connected part `x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}²` lies in `[0, λ₁ᵏ (x ⬝ x - c_{i₀}²)]`. If in addition
`0 < λ₁ < μ_{i₀}`, the normalized connected part `(x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}²) / μ_{i₀}ᵏ` is
bounded above by `exp (-Δ k) (x ⬝ x)`, with the gap `Δ = log (μ_{i₀} / λ₁)`.

## ii. Key results

- `Matrix.IsHermitian.connected_bounds` :
  `0 ≤ x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}² ≤ λ₁ᵏ (x ⬝ x - c_{i₀}²)`.
- `Matrix.IsHermitian.connected_le_exp` :
  `(x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}²) / μ_{i₀}ᵏ ≤ exp (-Δ k) (x ⬝ x)`.

-/

public section

open Matrix Finset

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}

/-- **The connected part is between `0` and `λ₁ᵏ ‖x_⊥‖²`**: if every eigenvalue other than the
vacuum `i₀` lies in `[0, λ₁]`, then
`0 ≤ x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}² ≤ λ₁ᵏ (x ⬝ x - c_{i₀}²)`. -/
theorem connected_bounds (hT : T.IsHermitian) (i0 : ι) {l1 : ℝ}
    (hlow : ∀ j, j ≠ i0 → 0 ≤ hT.eigenvalues j ∧ hT.eigenvalues j ≤ l1) (k : ℕ)
    (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ∧
      x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ≤
        l1 ^ k * (x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) := by
  have hsum : x ⬝ᵥ ((T ^ k) *ᵥ x) -
      hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 =
      ∑ j ∈ univ.erase i0, hT.eigenvalues j ^ k *
        ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2 := by
    rw [hT.dotProduct_pow_mulVec_eq_sum k x x]
    simp only [Real.norm_eq_abs, sq_abs, ← sq, Finset.sum_erase_eq_sub (Finset.mem_univ i0)]
  rw [hsum]
  constructor
  · exact sum_nonneg fun j hj ↦
      mul_nonneg (pow_nonneg (hlow j (Finset.ne_of_mem_erase hj)).1 _) (sq_nonneg _)
  · have hpar := hT.eigenvectorBasis.sum_erase_norm_repr_sq_eq (WithLp.toLp 2 x) i0
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
      simpa [RCLike.ofReal_real_eq_id] using
        (EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 x)).symm
    rw [hnorm] at hpar
    rw [← hpar, Finset.mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have h := hlow j (Finset.ne_of_mem_erase hj)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 k) (sq_nonneg _)

/-- **The connected correlation decays exponentially with the gap**: if `0 < λ₁ < μ_{i₀}` and
every other eigenvalue satisfies `0 ≤ μ_j ≤ λ₁` (`j ≠ i₀`), then with `Δ = log (μ_{i₀} / λ₁)`
the connected part of `x ⬝ Tᵏ x`, relative to `μ_{i₀}ᵏ`, is at most `exp (-Δ k) (x ⬝ x)`. -/
theorem connected_le_exp (hT : T.IsHermitian) (i0 : ι) {l1 : ℝ} (hl1 : 0 < l1)
    (hgap : l1 < hT.eigenvalues i0)
    (hlow : ∀ j, j ≠ i0 → 0 ≤ hT.eigenvalues j ∧ hT.eigenvalues j ≤ l1) (k : ℕ)
    (x : ι → ℝ) :
    (x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) /
        hT.eigenvalues i0 ^ k ≤
      Real.exp (-(Real.log (hT.eigenvalues i0 / l1) * k)) * (x ⬝ᵥ x) := by
  have hμ : 0 < hT.eigenvalues i0 := hl1.trans hgap
  have h := (hT.connected_bounds i0 hlow k x).2
  have hxx : x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ≤ x ⬝ᵥ x :=
    sub_le_self _ (sq_nonneg _)
  rw [div_le_iff₀ (pow_pos hμ k)]
  have hexp : Real.exp (-(Real.log (hT.eigenvalues i0 / l1) * k)) =
      (l1 / hT.eigenvalues i0) ^ k := by
    rw [← neg_mul, mul_comm, ← Real.log_inv, inv_div, Real.exp_natCast_mul,
      Real.exp_log (div_pos hl1 hμ)]
  rw [hexp]
  calc _ ≤ l1 ^ k * (x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) := h
    _ ≤ l1 ^ k * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hxx (pow_nonneg hl1.le _)
    _ = (l1 / hT.eigenvalues i0) ^ k * (x ⬝ᵥ x) * hT.eigenvalues i0 ^ k := by
        rw [div_pow]; field_simp

end Matrix.IsHermitian
