/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Power iteration in an orthonormal eigenbasis

`LinearMap.norm_pow_apply_sub_starProjection_le` bounds the residual using the
`OrthonormalBasis` coordinates of the eigenspace projection.
`LinearMap.norm_starProjection_mul_norm_pow_apply_sub_le` bounds the tangent of the angle
to an eigenspace after power iteration when the operator admits an `OrthonormalBasis` of
eigenvectors. The cross-multiplied form uses `Submodule.starProjection` and does not require the
projected vectors to be nonzero.
-/

public section

open Module.End

namespace LinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- In an orthonormal eigenbasis `b` of `T`, if all eigenvalues `d i ≠ lam` have norm at
most `r`, then `k` applications of `T` increase the residual by at most a factor of `r ^ k`. -/
theorem norm_pow_apply_sub_starProjection_le (T : E →ₗ[𝕜] E)
    (b : OrthonormalBasis ι 𝕜 E) {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i)
    {lam : 𝕜} {r : ℝ} (hrd : ∀ i, d i ≠ lam → ‖d i‖ ≤ r)
    [(eigenspace T lam).HasOrthogonalProjection] (v : E) (k : ℕ) :
    ‖(T ^ k) v - (eigenspace T lam).starProjection ((T ^ k) v)‖ ≤
      r ^ k * ‖v - (eigenspace T lam).starProjection v‖ := by  classical
  by_cases hall : ∀ i, d i = lam
  · have hzero (x : E) : x - (eigenspace T lam).starProjection x = 0 := by
      refine b.repr.injective (PiLp.ext fun i ↦ ?_)
      simp only [b.repr_sub_starProjection_eigenspace_apply_of_eigenbasis hbd,
        hall, ite_true, map_zero, PiLp.zero_apply]
    simp [hzero]
  have hr : 0 ≤ r := by
    obtain ⟨i, hi⟩ := not_forall.mp hall
    exact (norm_nonneg _).trans (hrd i hi)
  have hpow (i : ι) : (T ^ k) (b i) = d i ^ k • b i :=
    HasEigenvector.pow_apply ⟨mem_eigenspace_iff.mpr (hbd i), b.toBasis.ne_zero i⟩ k
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (pow_nonneg hr _) (norm_nonneg _)) ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [← b.repr_apply_apply, b.repr_sub_starProjection_eigenspace_apply_of_eigenbasis hbd,
    b.repr_apply_of_eigenbasis (T ^ k) hpow]
  split_ifs with hi
  · simp
  · rw [norm_mul, norm_pow, ← mul_pow]
    have hdk : ‖d i‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) (hrd i hi) _
    gcongr

/-- If `T` has an orthonormal eigenbasis `b` with eigenvalues `d`, and every `d i ≠ lam`
has norm at most `ρ * ‖lam‖`, then the tangent of the angle to the `lam`-eigenspace after
`k` steps is at most `ρ ^ k` times its initial value, whenever the two tangents are defined.
The cross-multiplied estimate also holds when either projected vector is zero. -/
theorem norm_starProjection_mul_norm_pow_apply_sub_le (T : E →ₗ[𝕜] E)
    (b : OrthonormalBasis ι 𝕜 E) {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i)
    {lam : 𝕜} {ρ : ℝ} (hρ : ∀ i, d i ≠ lam → ‖d i‖ ≤ ρ * ‖lam‖)
    [(eigenspace T lam).HasOrthogonalProjection] (v : E) (k : ℕ) :
    ‖(eigenspace T lam).starProjection v‖ *
        ‖(T ^ k) v - (eigenspace T lam).starProjection ((T ^ k) v)‖ ≤
      ρ ^ k * ‖v - (eigenspace T lam).starProjection v‖ *
        ‖(eigenspace T lam).starProjection ((T ^ k) v)‖ := by
  have hproj := b.starProjection_eigenspace_pow_apply_apply_of_eigenbasis hbd lam k v
  set P := (eigenspace T lam).starProjection
  calc
    ‖P v‖ * ‖(T ^ k) v - P ((T ^ k) v)‖ ≤
        ‖P v‖ * ((ρ * ‖lam‖) ^ k * ‖v - P v‖) := by
      exact mul_le_mul_of_nonneg_left
        (norm_pow_apply_sub_starProjection_le T b hbd hρ v k) (norm_nonneg _)
    _ = ρ ^ k * ‖v - P v‖ * ‖P ((T ^ k) v)‖ := by
      rw [hproj, norm_smul, norm_pow, mul_pow]
      ring

end LinearMap
