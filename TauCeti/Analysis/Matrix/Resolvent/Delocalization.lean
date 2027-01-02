/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Overlaps of eigenvectors and the resolvent

Let `e` be a unit eigenvector of a Hermitian matrix `B` for the eigenvalue `μ`. The squared overlap
of `e` with a vector `u` satisfies

`|Im z| * ‖uᴴ e‖ ^ 2 ≤ ‖μ - z‖ ^ 2 * |Im (uᴴ (B - z)⁻¹ u)|`.

At `z = μ + i η` with `η > 0` the right-hand side is `η ^ 2 * Im (uᴴ (B - z)⁻¹ u)`, so the overlap
is small if `η * Im (uᴴ (B - z)⁻¹ u)` is small for some `η > 0`. For matrices `B k`, this turns the
limits of `Im (uᴴ (B k - z)⁻¹ u)` off the real axis into a criterion for the overlaps to vanish in
the limit: if the eigenvalues tend to `x` and the limits `g η` at `z = x + i η` satisfy
`η * g η → 0` as `η ↓ 0`, then the overlaps tend to `0`. If `g η` is the imaginary part of the
transform `∫ (t - z)⁻¹ dμ(t)` of a measure `μ`, the condition says that `μ` has no atom at `x`.
Nothing is assumed about the other eigenvalues, so the criterion applies in the bulk and at the edge
of the spectrum as well as outside.

The criterion is applied to finite-rank perturbations in
`TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Delocalization`.

## Main results

* `Matrix.IsHermitian.abs_im_mul_norm_star_dotProduct_sq_le`: the bound for a single matrix.
* `TauCeti.tendsto_norm_star_dotProduct_sq_zero_of_tendsto_im`: the criterion for sequences.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ComplexOrder

/-- **An overlap bound from the resolvent.** Let `e` be a unit eigenvector of the Hermitian matrix
`B` for the eigenvalue `μ`. Then
`|Im z| * ‖uᴴ e‖ ^ 2 ≤ ‖μ - z‖ ^ 2 * |Im (uᴴ (B - z)⁻¹ u)|` for every vector `u` and every scalar
`z`. For real `z` the left-hand side vanishes. -/
theorem Matrix.IsHermitian.abs_im_mul_norm_star_dotProduct_sq_le {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.IsHermitian) {e : n → 𝕜} {μ : ℝ}
    (he : B *ᵥ e = (μ : 𝕜) • e) (he₁ : star e ⬝ᵥ e = 1) (u : n → 𝕜) (z : 𝕜) :
    |RCLike.im z| * ‖star u ⬝ᵥ e‖ ^ 2 ≤
      ‖(μ : 𝕜) - z‖ ^ 2 * |RCLike.im (star u ⬝ᵥ (B - z • 1)⁻¹ *ᵥ u)| := by
  rcases eq_or_ne (RCLike.im z) 0 with hz | hz
  · rw [hz, abs_zero, zero_mul]
    positivity
  rw [hB.im_star_dotProduct_inv_sub_smul_one_mulVec u z, abs_mul]
  set w := (B - z • 1)⁻¹ *ᵥ u
  have hu : (B - z • 1) *ᵥ w = u := mulVec_nonsing_inv_mulVec
    ((isUnit_iff_isUnit_det _).1 (hB.isUnit_sub_smul_one_of_im_ne_zero hz)) u
  -- Since `eᴴ (B - z) = (μ - z) eᴴ`, the conjugate of the overlap is `(μ - z) eᴴ w`.
  have heB : star e ⬝ᵥ B *ᵥ w = (μ : 𝕜) * (star e ⬝ᵥ w) := by
    have h := star_mulVec_dotProduct B e w
    rw [hB.eq, he, star_smul, smul_dotProduct, RCLike.star_def, RCLike.conj_ofReal,
      smul_eq_mul] at h
    exact h.symm
  have heu : star e ⬝ᵥ u = ((μ : 𝕜) - z) * (star e ⬝ᵥ w) := by
    rw [← hu]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      heB, sub_mul]
  have hcs : ‖star e ⬝ᵥ w‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ w) := by
    simpa [he₁, RCLike.normSq_eq_def'] using
      PosSemidef.one.normSq_star_dotProduct_mulVec_le e w
  calc |RCLike.im z| * ‖star u ⬝ᵥ e‖ ^ 2
      = ‖(μ : 𝕜) - z‖ ^ 2 * (|RCLike.im z| * ‖star e ⬝ᵥ w‖ ^ 2) := by
        rw [star_dotProduct, norm_star, heu, norm_mul]
        ring
    _ ≤ _ := by
      gcongr
      exact hcs.trans (le_abs_self _)

namespace TauCeti

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- **Overlaps vanish where the limiting spectral measure has no atom.** Let `B k` be matrices that
are eventually Hermitian and `u k` vectors, and let `e k` be unit eigenvectors of `B k` for
eigenvalues that tend to `x`. Suppose that for all small `η > 0` the imaginary parts of the
quadratic forms `uᴴ (B k - z)⁻¹ u` at `z = x + i η` tend to `g η`, and that `η * g η → 0` as
`η ↓ 0`. Then the squared overlaps `‖uᴴ e k‖ ^ 2` tend to `0`. -/
theorem tendsto_norm_star_dotProduct_sq_zero_of_tendsto_im {B : ∀ k, Matrix (ι k) (ι k) ℂ}
    (hB : ∀ᶠ k in l, (B k).IsHermitian) {u e : ∀ k, ι k → ℂ} {μ : κ → ℝ} {x : ℝ} {g : ℝ → ℝ}
    (hg : ∀ᶠ η : ℝ in 𝓝[>] 0, Tendsto (fun k ↦
      (star (u k) ⬝ᵥ (B k - (x + η * Complex.I : ℂ) • 1)⁻¹ *ᵥ u k).im) l (𝓝 (g η)))
    (hg₀ : Tendsto (fun η ↦ η * g η) (𝓝[>] 0) (𝓝 0)) (hμ : Tendsto μ l (𝓝 x))
    (he : ∀ᶠ k in l, B k *ᵥ e k = (μ k : ℂ) • e k) (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun k ↦ ha.trans_le (sq_nonneg _), fun a ha ↦ ?_⟩
  -- Fix `η` with `|η * g η| < a`. The bound at `z = x + i η` tends to this number.
  obtain ⟨η, ⟨hη, hηa⟩, hη₀⟩ := ((hg.and (hg₀.abs.eventually_lt_const
    (by rwa [abs_zero]))).and self_mem_nhdsWithin).exists
  have hlim : Tendsto (fun k ↦ η⁻¹ * (‖(μ k : ℂ) - (x + η * Complex.I)‖ ^ 2 *
      |(star (u k) ⬝ᵥ (B k - (x + η * Complex.I : ℂ) • 1)⁻¹ *ᵥ u k).im|)) l
      (𝓝 |η * g η|) := by
    have h₁ := ((Complex.continuous_ofReal.tendsto x).comp hμ).sub_const (x + η * Complex.I : ℂ)
    have h₂ : ‖(x : ℂ) - (x + η * Complex.I)‖ = η := by simp [abs_of_pos hη₀]
    refine (((h₁.norm.pow 2).mul hη.abs).const_mul η⁻¹).trans_eq ?_
    rw [h₂, abs_mul, abs_of_pos hη₀]
    field_simp
  filter_upwards [hlim.eventually_lt_const hηa, hB, he, he₁] with k hk hBk hek hek₁
  refine lt_of_le_of_lt ?_ hk
  rw [le_inv_mul_iff₀ hη₀]
  simpa [abs_of_pos hη₀] using
    hBk.abs_im_mul_norm_star_dotProduct_sq_le hek hek₁ (u k) (x + η * Complex.I : ℂ)

end TauCeti
