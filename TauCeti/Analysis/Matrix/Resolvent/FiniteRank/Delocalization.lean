/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.Delocalization
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Vanishing overlaps of eigenvectors of finite-rank perturbations

For the finite-rank perturbations `B k = H k + U Θ Uᴴ` of Hermitian matrices `H k`, the compressed
resolvents `N = Uᴴ (B k - z)⁻¹ U` are determined by those of `H k`, `M = Uᴴ (H k - z)⁻¹ U`, through
`(1 + M Θ) N = M`. If `M` tends to `σ • 1`, `Θ = diagonal θ` and `1 + θ i * σ ≠ 0` for every index
`i`, then `N` tends to the diagonal matrix with entries `σ / (1 + θ i * σ)`.

By `TauCeti.tendsto_norm_star_dotProduct_sq_zero_of_tendsto_im`, the limits of these entries at
`z = x + i η` decide whether the overlaps of the columns of `U` with unit eigenvectors of `B k`
vanish in the limit, if the eigenvalues tend to `x`: it is enough that their imaginary parts, times
`η`, tend to `0` as `η ↓ 0`.

## Main results

* `TauCeti.tendsto_conjTranspose_mul_inv_add_mul_mul_sub_smul_one_mul`: the limit of the compressed
  resolvents of finite-rank perturbations. The matrices need not be Hermitian.
* `TauCeti.tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im`: the criterion for finite-rank
  perturbations.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Matrix Topology

namespace TauCeti

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {m : Type*} [Fintype m] [DecidableEq m]

/-- **The compressed resolvent of a finite-rank perturbation in the limit.** Let `H k - z` be
eventually invertible. If `Uᴴ (H k - z)⁻¹ U` tends to `M` and `1 + M Θ` is invertible, then
`Uᴴ (H k + U Θ Uᴴ - z)⁻¹ U` tends to `(1 + M Θ)⁻¹ M`. In particular this holds for Hermitian
matrices `H k` and non-real `z`. -/
theorem tendsto_conjTranspose_mul_inv_add_mul_mul_sub_smul_one_mul {𝕜 : Type*} [RCLike 𝕜]
    {H : ∀ k, Matrix (ι k) (ι k) 𝕜} {U : ∀ k, Matrix (ι k) m 𝕜} {Θ M : Matrix m m 𝕜} {z : 𝕜}
    (hz : ∀ᶠ k in l, IsUnit (H k - z • 1))
    (hM : Tendsto (fun k ↦ (U k)ᴴ * (H k - z • 1)⁻¹ * U k) l (𝓝 M))
    (hdet : (1 + M * Θ).det ≠ 0) :
    Tendsto (fun k ↦ (U k)ᴴ * (H k + U k * Θ * (U k)ᴴ - z • 1)⁻¹ * U k) l
      (𝓝 ((1 + M * Θ)⁻¹ * M)) := by
  have hT := (hM.mul_const Θ).const_add 1
  refine (((continuousAt_id.matrix_inv hdet).tendsto.comp hT).mul hM).congr'
    (((hT.eventually_matrix_det_ne_zero hdet).and hz).mono fun k ⟨hk, hHk⟩ ↦ ?_)
  -- By the matrix determinant lemma, the perturbed matrix is invertible at `z` too.
  have hBk : IsUnit (H k + U k * Θ * (U k)ᴴ - z • 1) := by
    rw [isUnit_iff_isUnit_det] at hHk ⊢
    rw [add_sub_right_comm, det_add_mul _ _ hHk, ← Matrix.mul_assoc]
    exact hHk.mul (isUnit_iff_ne_zero.2 hk)
  -- The resolvent identity gives `(1 + M Θ) N = M` for the two compressed resolvents.
  have hres := inv_sub_smul_one_sub_inv_sub_smul_one (iff_of_true hHk hBk)
  rw [sub_self, zero_smul, add_zero, add_sub_cancel_left, sub_eq_iff_eq_add] at hres
  have hkey : (1 + (U k)ᴴ * (H k - z • 1)⁻¹ * U k * Θ) *
      ((U k)ᴴ * (H k + U k * Θ * (U k)ᴴ - z • 1)⁻¹ * U k) =
        (U k)ᴴ * (H k - z • 1)⁻¹ * U k := by
    conv_rhs => rw [hres]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, add_comm]
  exact (congrArg _ hkey.symm).trans (nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hk))

/-- **Vanishing overlaps for finite-rank perturbations.** Let `H k` be Hermitian matrices and let
`e k` be unit eigenvectors of `H k + U Θ Uᴴ`, `Θ = diagonal θ`, for eigenvalues that tend to `x`.
Suppose that for all small `η > 0` the compressed resolvents `Uᴴ (H k - z)⁻¹ U` at `z = x + i η`
tend to `σ η • 1` and `1 + θ j * σ η ≠ 0` for every `j`. If
`η * Im (σ η / (1 + θ i * σ η)) → 0` as `η ↓ 0`, then the squared overlap of `e k` with the column
`i` of `U k` tends to `0`. -/
theorem tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im {H : ∀ k, Matrix (ι k) (ι k) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m ℂ} {θ : m → ℝ} {e : ∀ k, ι k → ℂ}
    {μ : κ → ℝ} {x : ℝ} {σ : ℝ → ℂ} (hiso : ∀ᶠ η : ℝ in 𝓝[>] 0, Tendsto (fun k ↦
      (U k)ᴴ * (H k - (x + η * Complex.I : ℂ) • 1)⁻¹ * U k) l (𝓝 (σ η • 1)))
    (hne : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j, 1 + θ j * σ η ≠ 0) {i : m}
    (hσ : Tendsto (fun η ↦ η * (σ η / (1 + θ i * σ η)).im) (𝓝[>] 0) (𝓝 0))
    (hμ : Tendsto μ l (𝓝 x))
    (he : ∀ᶠ k in l,
      (H k + U k * diagonal (fun i ↦ (θ i : ℂ)) * (U k)ᴴ) *ᵥ e k = (μ k : ℂ) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  have hΘ : (diagonal fun i ↦ (θ i : ℂ)).IsHermitian := isHermitian_diagonal_ofReal θ
  refine tendsto_norm_star_dotProduct_sq_zero_of_tendsto_im
    (fun k ↦ (hH k).add (isHermitian_mul_mul_conjTranspose (U k) hΘ)) ?_ hσ hμ he he₁
  filter_upwards [hiso, hne, self_mem_nhdsWithin] with η hη hηne (hη₀ : 0 < η)
  have h1 : 1 + σ η • (1 : Matrix m m ℂ) * diagonal (fun i ↦ (θ i : ℂ)) =
      diagonal fun i ↦ 1 + θ i * σ η := by
    rw [smul_mul, Matrix.one_mul, ← diagonal_smul, ← diagonal_one, diagonal_add]
    simp [mul_comm]
  have h2 : σ η • (1 : Matrix m m ℂ) =
      (diagonal fun i ↦ 1 + θ i * σ η) * diagonal fun i ↦ σ η / (1 + θ i * σ η) := by
    simp only [diagonal_mul_diagonal, smul_one_eq_diagonal, mul_div_cancel₀ _ (hηne _)]
  have hdet : (diagonal fun i ↦ 1 + θ i * σ η).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ hηne j
  have h := tendsto_iff_tendsto_apply.1 (tendsto_conjTranspose_mul_inv_add_mul_mul_sub_smul_one_mul
    (.of_forall fun k ↦ (hH k).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hη₀.ne')) hη
    (h1 ▸ hdet)) i i
  rw [h1, h2, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hdet), diagonal_apply_eq] at h
  simpa only [conjTranspose_mul_mul_apply] using h

end TauCeti
