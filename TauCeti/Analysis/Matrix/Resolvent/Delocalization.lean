/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Overlaps of eigenvectors and the resolvent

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

The criterion is applied to finite-rank perturbations in
`TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Delocalization`.

## Main results

* `Matrix.IsHermitian.im_mul_norm_star_dotProduct_sq_le`: the bound for a single matrix.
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
`B` for the eigenvalue `μ`, and let `Im z > 0`. Then
`Im z * ‖uᴴ e‖ ^ 2 ≤ ‖μ - z‖ ^ 2 * Im (uᴴ (B - z)⁻¹ u)` for every vector `u`. -/
theorem Matrix.IsHermitian.im_mul_norm_star_dotProduct_sq_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.IsHermitian) {e : n → 𝕜} {μ : ℝ}
    (he : B *ᵥ e = (μ : 𝕜) • e) (he₁ : star e ⬝ᵥ e = 1) (u : n → 𝕜) {z : 𝕜}
    (hz : 0 < RCLike.im z) :
    RCLike.im z * ‖star u ⬝ᵥ e‖ ^ 2 ≤
      ‖(μ : 𝕜) - z‖ ^ 2 * RCLike.im (star u ⬝ᵥ (B - z • 1)⁻¹ *ᵥ u) := by
  rw [hB.im_star_dotProduct_inv_sub_smul_one_mulVec u z]
  set w := (B - z • 1)⁻¹ *ᵥ u
  have hu : (B - z • 1) *ᵥ w = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
      (hB.isUnit_sub_smul_one_of_im_ne_zero hz.ne')), one_mulVec]
  -- Since `eᴴ (B - z) = (μ - z) eᴴ`, the conjugate of the overlap is `(μ - z) eᴴ w`.
  have heu : star e ⬝ᵥ u = ((μ : 𝕜) - z) * (star e ⬝ᵥ w) := by
    have heB : star e ⬝ᵥ B *ᵥ w = (μ : 𝕜) * (star e ⬝ᵥ w) := by
      calc star e ⬝ᵥ B *ᵥ w = star (B *ᵥ e) ⬝ᵥ w := by rw [star_mulVec, hB.eq, dotProduct_mulVec]
        _ = _ := by rw [he, star_smul, smul_dotProduct, RCLike.star_def, RCLike.conj_ofReal,
          smul_eq_mul]
    rw [← hu]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      heB, sub_mul]
  have hcs : ‖star e ⬝ᵥ w‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ w) := by
    simpa [he₁, RCLike.normSq_eq_def'] using
      PosSemidef.one.normSq_star_dotProduct_mulVec_le e w
  calc RCLike.im z * ‖star u ⬝ᵥ e‖ ^ 2
      = ‖(μ : 𝕜) - z‖ ^ 2 * (RCLike.im z * ‖star e ⬝ᵥ w‖ ^ 2) := by
        rw [star_dotProduct, norm_star, heu, norm_mul]
        ring
    _ ≤ _ := by gcongr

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

end TauCeti
