/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.Resolvent.Secular
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Vanishing overlaps of eigenvectors of finite-rank perturbations

Let `e` be a unit eigenvector of a Hermitian matrix `B` for the eigenvalue `μ`. For `Im z > 0` the
squared overlap of `e` with a vector `u` satisfies

`Im z * ‖uᴴ e‖ ^ 2 ≤ ‖μ - z‖ ^ 2 * Im (uᴴ (B - z)⁻¹ u)`.

At `z = μ + i η` the right-hand side is `η ^ 2 * Im (uᴴ (B - z)⁻¹ u)`, so the overlap is small if
`η * Im (uᴴ (B - z)⁻¹ u)` is small for some `η > 0`. For matrices `B k`, this turns the limits of
`uᴴ (B k - z)⁻¹ u` off the real axis into a criterion for the overlaps to vanish in the limit: if
the eigenvalues tend to `x` and the limits `g η` at `z = x + i η` satisfy `η * Im (g η) → 0` as
`η ↓ 0`, then the overlaps tend to `0`. If `g` comes from the transform `∫ (t - z)⁻¹ dμ(t)` of a
measure `μ`, the condition says that `μ` has no atom at `x`. Nothing is assumed about the other
eigenvalues, so the criterion applies in the bulk and at the edge of the spectrum as well as
outside.

For the finite-rank perturbations `B k = H k + U Θ Uᴴ` of Hermitian matrices `H k`, the compressed
resolvents `N = Uᴴ (B k - z)⁻¹ U` are determined by those of `H k`, `M = Uᴴ (H k - z)⁻¹ U`, through
`(1 + M Θ) N = M`. If `M` tends to `σ • 1` and `Θ = diagonal θ`, then `N` tends to the diagonal
matrix with entries `σ / (1 + θ i * σ)`, and the criterion applies to these entries.

## Main results

* `Matrix.IsHermitian.im_mul_norm_star_dotProduct_sq_le`: the bound for a single matrix.
* `TauCeti.tendsto_norm_star_dotProduct_sq_zero_of_tendsto_im`: the criterion for sequences.
* `TauCeti.tendsto_conjTranspose_mul_inv_add_mul_mul_sub_smul_one_mul`: the limit of the compressed
  resolvents of finite-rank perturbations.
* `TauCeti.tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im`: the criterion for finite-rank
  perturbations.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Matrix Topology

/-- **An overlap bound from the resolvent.** Let `e` be a unit eigenvector of the Hermitian matrix
`B` for the eigenvalue `μ`, and let `Im z > 0`. Then
`Im z * ‖uᴴ e‖ ^ 2 ≤ ‖μ - z‖ ^ 2 * Im (uᴴ (B - z)⁻¹ u)` for every vector `u`. -/
theorem Matrix.IsHermitian.im_mul_norm_star_dotProduct_sq_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.IsHermitian) {e : n → 𝕜} {μ : ℝ}
    (he : B *ᵥ e = (μ : 𝕜) • e) (he₁ : star e ⬝ᵥ e = 1) (u : n → 𝕜) {z : 𝕜}
    (hz : 0 < RCLike.im z) :
    RCLike.im z * ‖star u ⬝ᵥ e‖ ^ 2 ≤
      ‖(μ : 𝕜) - z‖ ^ 2 * RCLike.im (star u ⬝ᵥ (B - z • 1)⁻¹ *ᵥ u) := by
  set w := (B - z • 1)⁻¹ *ᵥ u
  have hz' := hB.notMem_spectrum_of_im_ne_zero hz.ne'
  have hu : (B - z • 1) *ᵥ w = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
      (isUnit_sub_smul_one_of_notMem_spectrum hz')), one_mulVec]
  -- Since `eᴴ (B - z) = (μ - z) eᴴ`, the conjugate of the overlap is `(μ - z) eᴴ w`.
  have heu : star e ⬝ᵥ u = ((μ : 𝕜) - z) * (star e ⬝ᵥ w) := by
    have heB : star e ᵥ* B = (μ : 𝕜) • star e := by
      rw [← hB.eq, ← star_mulVec, he, star_smul, RCLike.star_def, RCLike.conj_ofReal]
    rw [← hu, sub_mulVec, dotProduct_sub, dotProduct_mulVec, heB, smul_mulVec, one_mulVec,
      smul_dotProduct, dotProduct_smul, ← sub_smul, smul_eq_mul]
  have hcs : ‖star e ⬝ᵥ w‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ w) := by
    have h₁ : ‖WithLp.toLp 2 e‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_star_dotProduct_self, he₁, norm_one]
    have h₂ : RCLike.re (star w ⬝ᵥ w) = ‖WithLp.toLp 2 w‖ ^ 2 := by
      rw [EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 w), RCLike.ofReal_re]
    have h := norm_inner_le_norm (𝕜 := 𝕜) (WithLp.toLp 2 e) (WithLp.toLp 2 w)
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
    rw [h₂]
    simpa [mul_pow, h₁] using pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hB.im_star_dotProduct_inv_sub_smul_one_mulVec u z, star_dotProduct, norm_star, heu,
    norm_mul, mul_pow, mul_left_comm]
  gcongr

namespace TauCeti

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- **Overlaps vanish where the limiting spectral measure has no atom.** Let `B k` be Hermitian
matrices and `u k` vectors, and let `e k` be unit eigenvectors of `B k` for eigenvalues that tend to
`x`. Suppose that for all small `η > 0` the quadratic forms `uᴴ (B k - z)⁻¹ u` at `z = x + i η` tend
to `g η`, and that `η * Im (g η) → 0` as `η ↓ 0`. Then the squared overlaps `‖uᴴ e k‖ ^ 2` tend to
`0`. -/
theorem tendsto_norm_star_dotProduct_sq_zero_of_tendsto_im {B : ∀ k, Matrix (ι k) (ι k) ℂ}
    (hB : ∀ k, (B k).IsHermitian) {u e : ∀ k, ι k → ℂ} {μ : κ → ℝ} {x : ℝ} {g : ℝ → ℂ}
    (hg : ∀ᶠ η : ℝ in 𝓝[>] 0, Tendsto (fun k ↦
      star (u k) ⬝ᵥ (B k - (x + η * Complex.I : ℂ) • 1)⁻¹ *ᵥ u k) l (𝓝 (g η)))
    (hg₀ : Tendsto (fun η ↦ η * (g η).im) (𝓝[>] 0) (𝓝 0)) (hμ : Tendsto μ l (𝓝 x))
    (he : ∀ᶠ k in l, B k *ᵥ e k = (μ k : ℂ) • e k) (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun k ↦ ha.trans_le (sq_nonneg _), fun a ha ↦ ?_⟩
  -- Fix `η` with `η * Im (g η) < a`. The bound at `z = x + i η` tends to this number.
  obtain ⟨η, ⟨hη, hηa⟩, hη₀⟩ :=
    ((hg.and (hg₀.eventually_lt_const ha)).and self_mem_nhdsWithin).exists
  have hlim : Tendsto (fun k ↦ η⁻¹ * (‖(μ k : ℂ) - (x + η * Complex.I)‖ ^ 2 *
      (star (u k) ⬝ᵥ (B k - (x + η * Complex.I : ℂ) • 1)⁻¹ *ᵥ u k).im)) l
      (𝓝 (η * (g η).im)) := by
    have h₁ := ((Complex.continuous_ofReal.tendsto x).comp hμ).sub_const (x + η * Complex.I : ℂ)
    have h₂ : ‖(x : ℂ) - (x + η * Complex.I)‖ = η := by simp [abs_of_pos hη₀]
    refine (((h₁.norm.pow 2).mul ((Complex.continuous_im.tendsto _).comp hη)).const_mul
      η⁻¹).trans_eq ?_
    rw [h₂]
    field_simp
  filter_upwards [hlim.eventually_lt_const hηa, he, he₁] with k hk hek hek₁
  refine lt_of_le_of_lt ?_ hk
  rw [le_inv_mul_iff₀ hη₀]
  simpa using (hB k).im_mul_norm_star_dotProduct_sq_le hek hek₁ (u k)
    (z := (x + η * Complex.I : ℂ)) (by simpa using hη₀)

section FiniteRank

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The compressed resolvent of a finite-rank perturbation in the limit.** Let `H k` and `Θ` be
Hermitian and `z` not real. If `Uᴴ (H k - z)⁻¹ U` tends to `M` and `1 + M Θ` is invertible, then
`Uᴴ (H k + U Θ Uᴴ - z)⁻¹ U` tends to `(1 + M Θ)⁻¹ M`. -/
theorem tendsto_conjTranspose_mul_inv_add_mul_mul_sub_smul_one_mul {𝕜 : Type*} [RCLike 𝕜]
    {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m 𝕜}
    {Θ M : Matrix m m 𝕜} (hΘ : Θ.IsHermitian) {z : 𝕜} (hz : RCLike.im z ≠ 0)
    (hM : Tendsto (fun k ↦ (U k)ᴴ * (H k - z • 1)⁻¹ * U k) l (𝓝 M))
    (hdet : (1 + M * Θ).det ≠ 0) :
    Tendsto (fun k ↦ (U k)ᴴ * (H k + U k * Θ * (U k)ᴴ - z • 1)⁻¹ * U k) l
      (𝓝 ((1 + M * Θ)⁻¹ * M)) := by
  have hT := (hM.mul_const Θ).const_add 1
  refine (((continuousAt_id.matrix_inv hdet).tendsto.comp hT).mul hM).congr'
    ((hT.eventually_matrix_det_ne_zero hdet).mono fun k hk ↦ ?_)
  -- The resolvent identity gives `(1 + M Θ) N = M` for the two compressed resolvents.
  have hres := (hH k).inv_sub_smul_one_sub_inv_sub_smul_one
    ((hH k).add (isHermitian_mul_mul_conjTranspose (U k) hΘ)) hz hz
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
    hH hΘ (by simpa using hη₀.ne') hη (h1 ▸ hdet)) i i
  rw [h1, h2, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hdet), diagonal_apply_eq] at h
  simpa only [conjTranspose_mul_mul_apply] using h

end FiniteRank

end TauCeti
