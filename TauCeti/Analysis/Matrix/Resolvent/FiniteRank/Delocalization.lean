/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.Delocalization
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Vanishing overlaps of eigenvectors of finite-rank perturbations

For the finite-rank perturbations `B k = H k + U Θ Uᴴ` of Hermitian matrices `H k` and non-real `z`,
the compressed resolvents `N = Uᴴ (B k - z)⁻¹ U` are determined by those of `H k`,
`M = Uᴴ (H k - z)⁻¹ U`: if `1 + M Θ` is invertible, then `N = (1 + M Θ)⁻¹ M`. Limits of the matrices
`M` off the real axis therefore give limits of `N`
(`TauCeti.tendsto_mul_inv_add_mul_mul_mul`).

By `TauCeti.tendsto_norm_star_dotProduct_sq_zero_of_tendsto_im`, the limits of the diagonal entries
of `N` at `z = x + i η` decide whether the overlaps of the columns of `U` with unit eigenvectors of
`B k` vanish in the limit, if the eigenvalues tend to `x`: it is enough that their imaginary parts,
times `η`, tend to `0` as `η ↓ 0`. If `M` tends to `σ • 1` and `Θ = diagonal θ`, then the limit of
`N` is the diagonal matrix with entries `σ / (1 + θ i * σ)`.

## Main results

* `TauCeti.tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im`: the criterion for finite-rank
  perturbations with a Hermitian matrix `Θ`.
* `TauCeti.tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im_of_smul_one`: the criterion for
  isotropic limits and a diagonal matrix `Θ`.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Matrix Topology

namespace TauCeti

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {m : Type*} [Fintype m] [DecidableEq m] {H : ∀ k, Matrix (ι k) (ι k) ℂ}
  (hH : ∀ᶠ k in l, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m ℂ} {e : ∀ k, ι k → ℂ} {μ : κ → ℝ}
  {x : ℝ}

include hH

/-- **Vanishing overlaps for finite-rank perturbations.** Let the matrices `H k` be eventually
Hermitian, let `Θ` be Hermitian, and let `e k` be unit eigenvectors of `H k + U Θ Uᴴ` for
eigenvalues that tend to `x`. Suppose that for all small `η > 0` the compressed resolvents
`Uᴴ (H k - z)⁻¹ U` at `z = x + i η` tend to `M η`, and `1 + M η * Θ` is invertible. If `η` times the
imaginary part of the diagonal entry `i` of `(1 + M η * Θ)⁻¹ * M η` tends to `0` as `η ↓ 0`, then
the squared overlap of `e k` with the column `i` of `U k` tends to `0`. -/
theorem tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im {Θ : Matrix m m ℂ}
    (hΘ : Θ.IsHermitian) {M : ℝ → Matrix m m ℂ} (hM : ∀ᶠ η : ℝ in 𝓝[>] 0, Tendsto (fun k ↦
      (U k)ᴴ * (H k - (x + η * Complex.I : ℂ) • 1)⁻¹ * U k) l (𝓝 (M η)))
    (hdet : ∀ᶠ η : ℝ in 𝓝[>] 0, (1 + M η * Θ).det ≠ 0) {i : m}
    (hη : Tendsto (fun η ↦ η * (((1 + M η * Θ)⁻¹ * M η) i i).im) (𝓝[>] 0) (𝓝 0))
    (hμ : Tendsto μ l (𝓝 x))
    (he : ∀ᶠ k in l, (H k + U k * Θ * (U k)ᴴ) *ᵥ e k = (μ k : ℂ) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  refine tendsto_norm_star_dotProduct_sq_zero_of_tendsto_im
    (hH.mono fun k hk ↦ hk.add (isHermitian_mul_mul_conjTranspose (U k) hΘ)) ?_ hη hμ he he₁
  filter_upwards [hM, hdet, self_mem_nhdsWithin] with η hMη hdetη (hη₀ : 0 < η)
  have h := tendsto_iff_tendsto_apply.1 (tendsto_mul_inv_add_mul_mul_mul
    (hH.mono fun k hk ↦ hk.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hη₀.ne'))
    hMη hdetη) i i
  simp only [conjTranspose_mul_mul_apply, ← add_sub_right_comm] at h
  exact (Complex.continuous_im.tendsto _).comp h

/-- **Vanishing overlaps for finite-rank perturbations, isotropic case.** Let the matrices `H k` be
eventually Hermitian and let `e k` be unit eigenvectors of `H k + U Θ Uᴴ`, `Θ = diagonal θ`, for
eigenvalues that tend to `x`. Suppose that for all small `η > 0` the compressed resolvents
`Uᴴ (H k - z)⁻¹ U` at `z = x + i η` tend to `σ η • 1`, and `1 + θ j * σ η ≠ 0` for every `j`. If
`η * Im (σ η / (1 + θ i * σ η)) → 0` as `η ↓ 0`, then the squared overlap of `e k` with the column
`i` of `U k` tends to `0`. -/
theorem tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im_of_smul_one {θ : m → ℝ} {σ : ℝ → ℂ}
    (hiso : ∀ᶠ η : ℝ in 𝓝[>] 0, Tendsto (fun k ↦
      (U k)ᴴ * (H k - (x + η * Complex.I : ℂ) • 1)⁻¹ * U k) l (𝓝 (σ η • 1)))
    (hne : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j, 1 + θ j * σ η ≠ 0) {i : m}
    (hσ : Tendsto (fun η ↦ η * (σ η / (1 + θ i * σ η)).im) (𝓝[>] 0) (𝓝 0))
    (hμ : Tendsto μ l (𝓝 x))
    (he : ∀ᶠ k in l,
      (H k + U k * diagonal (fun i ↦ (θ i : ℂ)) * (U k)ᴴ) *ᵥ e k = (μ k : ℂ) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  have h1 (η : ℝ) : 1 + σ η • (1 : Matrix m m ℂ) * diagonal (fun i ↦ (θ i : ℂ)) =
      diagonal fun i ↦ 1 + θ i * σ η := by
    rw [smul_mul, Matrix.one_mul, ← diagonal_smul, ← diagonal_one, diagonal_add]
    simp [mul_comm]
  have hdet : ∀ᶠ η : ℝ in 𝓝[>] 0,
      (1 + σ η • (1 : Matrix m m ℂ) * diagonal (fun i ↦ (θ i : ℂ))).det ≠ 0 :=
    hne.mono fun η hη ↦ by
      rw [h1, det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ ↦ hη j
  refine tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im hH (isHermitian_diagonal_ofReal θ)
    hiso hdet (hσ.congr' ?_) hμ he he₁
  filter_upwards [hne, hdet] with η hη hdetη
  have h2 : σ η • (1 : Matrix m m ℂ) =
      (diagonal fun i ↦ 1 + θ i * σ η) * diagonal fun i ↦ σ η / (1 + θ i * σ η) := by
    simp only [diagonal_mul_diagonal, smul_one_eq_diagonal, mul_div_cancel₀ _ (hη _)]
  have h3 : (1 + σ η • (1 : Matrix m m ℂ) * diagonal (fun i ↦ (θ i : ℂ)))⁻¹ * σ η • 1 =
      diagonal fun i ↦ σ η / (1 + θ i * σ η) := by
    rw [h1] at hdetη ⊢
    rw [h2, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hdetη)]
  exact congrArg (fun w : ℂ ↦ η * w.im) ((congrFun₂ h3 i i).trans (diagonal_apply_eq _ _)).symm

end TauCeti
