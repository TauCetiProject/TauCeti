/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.PowerIteration
import TauCeti.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Shifted inverse iteration

Let `T` be an operator on a finite-dimensional inner product space over `𝕜 = ℝ` or `ℂ` with an
orthonormal basis `b` of eigenvectors, `T (b i) = d i • b i`, and let `P` be the orthogonal
projection onto the eigenspace of `λ`. One step of inverse iteration with shift `σ` replaces `x`
by `y = (T - σ)⁻¹ x`. If every eigenvalue `d i ≠ λ` lies at distance at least `δ` from `λ`, then

  `(δ - ‖λ - σ‖) ‖P x‖ ‖y - P y‖ ≤ ‖λ - σ‖ ‖x - P x‖ ‖P y‖`.

When `‖λ - σ‖ < δ` and `P x ≠ 0`, this says that the step multiplies the tangent
`‖x - P x‖ / ‖P x‖` of the angle between `x` and the eigenspace by at most
`‖λ - σ‖ / (δ - ‖λ - σ‖)`; as `σ` approaches `λ` the factor tends to `0`, which is what makes
the Rayleigh quotient shift converge fast. The inverse is Mathlib's `Ring.inverse`, which is `0`
when `σ` is an eigenvalue; then `y = 0` and both sides vanish.

The bound is read off coordinates in the eigenbasis. The projection `P` keeps the coordinates of
index `i` with `d i = λ` and kills the others
(`OrthonormalBasis.repr_starProjection_eigenspace_apply_of_eigenbasis`), so `P` commutes with `T`
and `P x = (λ - σ) • P y` whenever `T y - σ • y = x`. On the other indices
`‖d i - σ‖ ≥ ‖d i - λ‖ - ‖λ - σ‖ ≥ δ - ‖λ - σ‖`, which bounds `‖y - P y‖` by `‖x - P x‖`.

The bound is attained: for `T = diag(0, 1)`, `λ = 0`, `δ = 1`, `x = (1, 1)` and `σ = ε` with
`0 < ε < 1`, `y = (-1/ε, 1/(1 - ε))` and both sides equal `1`. It fails if `δ` exceeds the gap:
with `δ = 2`, `σ = 1/2` and the same `x`, `y = (-2, 2)`, the left side is `3` and the right side
`1`.

With a fixed shift `σ` that is not an eigenvalue, `k` steps of inverse iteration are `k` steps of
power iteration for `(T - σ)⁻¹`. If `T - σ` is invertible and `T v = μ • v`, then
`(T - σ)⁻¹ v = (μ - σ)⁻¹ • v`, and the eigenspace of `(T - σ)⁻¹` for `(λ - σ)⁻¹` is the eigenspace
of `T` for `λ`. So `(T - σ)⁻¹` has the same orthonormal eigenbasis, and the tangent bound for
power iteration (`LinearMap.norm_starProjection_mul_norm_pow_apply_sub_le`) gives: if
`‖λ - σ‖ ≤ ρ ‖d i - σ‖` whenever `d i ≠ λ`, then with `y = (T - σ)⁻ᵏ x`,

  `‖P x‖ ‖y - P y‖ ≤ ρᵏ ‖x - P x‖ ‖P y‖`,

so that the tangent shrinks by at most `ρᵏ`, the best `ρ` being
`‖λ - σ‖ / min_{d i ≠ λ} ‖d i - σ‖`. This also holds when `σ` is an eigenvalue, with the junk value
`(T - σ)⁻¹ = 0`.

## Main results

* `LinearMap.sub_mul_norm_starProjection_mul_norm_sub_le_of_sub_smul_eq`: the tangent bound for
  any `y` with `T y - σ • y = x`.
* `ContinuousLinearMap.sub_mul_norm_starProjection_mul_norm_inverse_apply_sub_le`: the tangent
  bound for one step `y = (T - σ)⁻¹ x` of shifted inverse iteration.
* `ContinuousLinearMap.inverse_sub_smul_one_apply_of_apply_eq_smul` and
  `ContinuousLinearMap.eigenspace_inverse_sub_smul_one`: the eigenvectors and eigenspaces of
  `(T - σ)⁻¹` when `T - σ` is invertible.
* `ContinuousLinearMap.norm_starProjection_mul_norm_inverse_pow_apply_sub_le`: the tangent bound
  for `k` steps `y = (T - σ)⁻ᵏ x` of inverse iteration with a fixed shift.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  (4.5), p. 89, for the rate `|λ - σ| / |μ - σ|` of inverse iteration with a fixed shift.
* Peter Arbenz, *Lecture Notes on Solving Large Scale Eigenvalue Problems*, ETH Zürich (2016),
  proof of Theorem 7.14, pp. 141–142, reproducing Parlett's one-step bound in terms of the gap.
-/

public section

open Module.End
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- **Tangent bound for a shifted inverse step.** Let `T` have an orthonormal eigenbasis `(b, d)`,
let every eigenvalue `d i ≠ λ` lie at distance at least `δ` from `λ`, and let `P` be the orthogonal
projection onto the eigenspace of `λ`. If `T y - σ • y = x`, then
`(δ - ‖λ - σ‖) ‖P x‖ ‖y - P y‖ ≤ ‖λ - σ‖ ‖x - P x‖ ‖P y‖`. -/
theorem sub_mul_norm_starProjection_mul_norm_sub_le_of_sub_smul_eq (T : E →ₗ[𝕜] E)
    (b : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜) (hbd : ∀ i, T (b i) = d i • b i) {lam σ : 𝕜}
    {δ : ℝ} (hδ : ∀ i, d i ≠ lam → δ ≤ ‖d i - lam‖)
    [(eigenspace T lam).HasOrthogonalProjection] {x y : E} (hxy : T y - σ • y = x) :
    (δ - ‖lam - σ‖) * ‖(eigenspace T lam).starProjection x‖ *
        ‖y - (eigenspace T lam).starProjection y‖ ≤
      ‖lam - σ‖ * ‖x - (eigenspace T lam).starProjection x‖ *
        ‖(eigenspace T lam).starProjection y‖ := by
  subst hxy
  set P := (eigenspace T lam).starProjection
  have hPx : P (T y - σ • y) = (lam - σ) • P y := by
    rw [map_sub, map_smul, b.starProjection_eigenspace_apply_apply_of_eigenbasis hbd, sub_smul]
  rcases lt_or_ge (δ - ‖lam - σ‖) 0 with hc | hc
  · -- A negative factor makes the left side nonpositive.
    calc _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)
      _ ≤ _ := by positivity
  -- Off the eigenspace, every coordinate of `T y - σ • y` is at least `δ - ‖λ - σ‖` times that
  -- of `y`.
  have hsq : ((δ - ‖lam - σ‖) * ‖y - P y‖) ^ 2 ≤ ‖T y - σ • y - P (T y - σ • y)‖ ^ 2 := by
    rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
    gcongr with i
    simp only [← b.repr_apply_apply, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, P, b.repr_starProjection_eigenspace_apply_of_eigenbasis hbd,
      b.repr_apply_of_eigenbasis T hbd]
    split_ifs with h
    · simp
    · have hσ : δ - ‖lam - σ‖ ≤ ‖d i - σ‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (d i) σ lam
        rw [norm_sub_rev σ lam] at this
        linarith [hδ i h]
      simp only [mul_zero, sub_zero]
      rw [← sub_mul, norm_mul, mul_pow]
      gcongr
  have hle : (δ - ‖lam - σ‖) * ‖y - P y‖ ≤ ‖T y - σ • y - P (T y - σ • y)‖ :=
    (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _) two_ne_zero).1 hsq
  calc (δ - ‖lam - σ‖) * ‖P (T y - σ • y)‖ * ‖y - P y‖
      = ‖lam - σ‖ * ‖P y‖ * ((δ - ‖lam - σ‖) * ‖y - P y‖) := by
        rw [hPx, norm_smul]; ring
    _ ≤ ‖lam - σ‖ * ‖P y‖ * ‖T y - σ • y - P (T y - σ • y)‖ := by gcongr
    _ = _ := by ring

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- **One step of shifted inverse iteration.** Let `T` have an orthonormal eigenbasis `(b, d)`,
let every eigenvalue `d i ≠ λ` lie at distance at least `δ` from `λ`, and let `P` be the orthogonal
projection onto the eigenspace of `λ`. For every shift `σ` and every `x`, with
`y = (T - σ)⁻¹ x` (Mathlib's `Ring.inverse`, `0` when `σ` is an eigenvalue),
`(δ - ‖λ - σ‖) ‖P x‖ ‖y - P y‖ ≤ ‖λ - σ‖ ‖x - P x‖ ‖P y‖`. When `‖λ - σ‖ < δ` and `P x ≠ 0`, the
step multiplies the tangent of the angle between `x` and the eigenspace by at most
`‖λ - σ‖ / (δ - ‖λ - σ‖)` (Saad, (4.5); Arbenz, proof of Theorem 7.14). -/
theorem sub_mul_norm_starProjection_mul_norm_inverse_apply_sub_le (T : E →L[𝕜] E)
    (b : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜) (hbd : ∀ i, T (b i) = d i • b i) {lam σ : 𝕜}
    {δ : ℝ} (hδ : ∀ i, d i ≠ lam → δ ≤ ‖d i - lam‖)
    [(eigenspace (T : E →ₗ[𝕜] E) lam).HasOrthogonalProjection] (x : E) :
    (δ - ‖lam - σ‖) * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ *
        ‖Ring.inverse (T - σ • 1) x -
          (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection (Ring.inverse (T - σ • 1) x)‖ ≤
      ‖lam - σ‖ * ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ *
        ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection (Ring.inverse (T - σ • 1) x)‖ := by
  by_cases hu : IsUnit (T - σ • 1)
  · have hxy : (T : E →ₗ[𝕜] E) (Ring.inverse (T - σ • 1) x) - σ • Ring.inverse (T - σ • 1) x =
        x := by
      simpa using congr($(Ring.mul_inverse_cancel _ hu) x)
    exact LinearMap.sub_mul_norm_starProjection_mul_norm_sub_le_of_sub_smul_eq _ b d hbd hδ hxy
  · simp [Ring.inverse_non_unit _ hu]

/-- **Inverse iteration with a fixed shift.** Let `T` have an orthonormal eigenbasis `(b, d)`, let
`P` be the orthogonal projection onto the eigenspace of `λ`, and let `ρ` satisfy
`‖λ - σ‖ ≤ ρ ‖d i - σ‖` whenever `d i ≠ λ`. Then for every `x` and `k`, with
`y = (T - σ)⁻ᵏ x` (Mathlib's `Ring.inverse`, `0` when `σ` is an eigenvalue),
`‖P x‖ ‖y - P y‖ ≤ ρᵏ ‖x - P x‖ ‖P y‖`. When `σ` is not an eigenvalue and `P x ≠ 0`, so that
`P y = (λ - σ)⁻ᵏ P x ≠ 0`, `k` steps of inverse iteration multiply the tangent of the angle
between `x` and the eigenspace by at most `ρᵏ`, where the best `ρ` is
`‖λ - σ‖ / min_{d i ≠ λ} ‖d i - σ‖` (Saad, (4.5)). -/
theorem norm_starProjection_mul_norm_inverse_pow_apply_sub_le (T : E →L[𝕜] E)
    (b : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜) (hbd : ∀ i, T (b i) = d i • b i) {lam σ : 𝕜}
    {ρ : ℝ} (hρ : ∀ i, d i ≠ lam → ‖lam - σ‖ ≤ ρ * ‖d i - σ‖)
    [(eigenspace (T : E →ₗ[𝕜] E) lam).HasOrthogonalProjection] (x : E) (k : ℕ) :
    ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ *
        ‖(Ring.inverse (T - σ • 1) ^ k) x -
          (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection ((Ring.inverse (T - σ • 1) ^ k) x)‖ ≤
      ρ ^ k * ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ *
        ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection ((Ring.inverse (T - σ • 1) ^ k) x)‖ := by
  set P := (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
  by_cases hu : IsUnit (T - σ • 1)
  swap
  · -- If `σ` is an eigenvalue, the iterates vanish from the first step on.
    rcases k with _ | k
    · simp [mul_comm]
    · simp [Ring.inverse_non_unit _ hu]
  have hinj (z : E) (hz : (T - σ • 1) z = 0) : z = 0 := by
    simpa [hz] using congr($(Ring.inverse_mul_cancel _ hu) z).symm
  rcases eq_or_ne lam σ with rfl | hlσ
  · -- If `σ = λ` is not an eigenvalue, the eigenspace is `⊥` and `P = 0`.
    have hP (z : E) : P z = 0 := by
      refine hinj _ ?_
      simpa [sub_eq_zero] using
        mem_eigenspace_iff.1 ((eigenspace (T : E →ₗ[𝕜] E) lam).starProjection_apply_mem z)
    simp [hP]
  -- Otherwise `(T - σ)⁻¹` has the orthonormal eigenbasis `(b, (d - σ)⁻¹)`, and its eigenspace for
  -- `(λ - σ)⁻¹` is that of `T` for `λ`, so the tangent bound for power iteration applies.
  have hbS (i : ι) :
      ((Ring.inverse (T - σ • 1) : E →L[𝕜] E) : E →ₗ[𝕜] E) (b i) = (d i - σ)⁻¹ • b i :=
    inverse_sub_smul_one_apply_of_apply_eq_smul hu (hbd i)
  have hρ' (i : ι) (hi : (d i - σ)⁻¹ ≠ (lam - σ)⁻¹) : ‖(d i - σ)⁻¹‖ ≤ ρ * ‖(lam - σ)⁻¹‖ := by
    have hdi : d i ≠ lam := fun h ↦ hi (by rw [h])
    have hdσ : 0 < ‖d i - σ‖ := by
      refine norm_pos_iff.2 fun h ↦ b.toBasis.ne_zero i (hinj _ ?_)
      simp [hbd, sub_eq_zero.1 h]
    rw [norm_inv, norm_inv, ← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ hdσ (norm_pos_iff.2 (sub_ne_zero.2 hlσ))]
    linarith [hρ i hdi]
  -- The projection carries an instance on its subspace, so generalize the subspace before
  -- replacing one eigenspace by the other.
  have key : ∀ (U : Submodule 𝕜 E) [U.HasOrthogonalProjection],
      U = eigenspace ((Ring.inverse (T - σ • 1) : E →L[𝕜] E) : E →ₗ[𝕜] E) (lam - σ)⁻¹ →
      ‖U.starProjection x‖ * ‖(Ring.inverse (T - σ • 1) ^ k) x -
          U.starProjection ((Ring.inverse (T - σ • 1) ^ k) x)‖ ≤
        ρ ^ k * ‖x - U.starProjection x‖ *
          ‖U.starProjection ((Ring.inverse (T - σ • 1) ^ k) x)‖ := by
    rintro U _ rfl
    have h := LinearMap.norm_starProjection_mul_norm_pow_apply_sub_le _ b hbS hρ' x k
    rwa [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] at h
  exact key _ (eigenspace_inverse_sub_smul_one hu lam).symm

end ContinuousLinearMap
