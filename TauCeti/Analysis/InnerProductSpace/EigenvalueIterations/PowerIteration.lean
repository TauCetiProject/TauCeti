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

`LinearMap.norm_starProjection_mul_norm_pow_apply_sub_le` bounds the tangent of the angle
to an eigenspace after power iteration when the operator admits an `OrthonormalBasis` of
eigenvectors. The cross-multiplied form uses `Submodule.starProjection` and does not require the
projected vectors to be nonzero.
-/

public section

open Module.End

namespace LinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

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
  classical
  set P := (eigenspace T lam).starProjection
  have hoff (x : E) (i : ι) : b.repr (x - P x) i = if d i = lam then 0 else b.repr x i := by
    simp only [map_sub, PiLp.sub_apply, P, b.repr_starProjection_eigenspace_apply_of_eigenbasis hbd]
    split_ifs <;> simp
  by_cases hall : ∀ i, d i = lam
  · have hzero (x : E) : x - P x = 0 := by
      refine b.repr.injective (PiLp.ext fun i ↦ ?_)
      simp only [hoff, hall, ite_true, map_zero, PiLp.zero_apply]
    simp [hzero]
  have hr : 0 ≤ ρ * ‖lam‖ := by
    obtain ⟨i, hi⟩ := not_forall.mp hall
    exact (norm_nonneg _).trans (hρ i hi)
  have hproj : P ((T ^ k) v) = lam ^ k • P v := by
    have hstep (x : E) : P (T x) = lam • P x :=
      b.starProjection_eigenspace_apply_apply_of_eigenbasis hbd lam x
    induction k with
    | zero => simp
    | succ k ih =>
        -- One more application of `T` multiplies the projected component by `lam`.
        rw [pow_succ', mul_apply_eq_comp, hstep, ih, smul_smul, pow_succ']
  have hpow (i : ι) : (T ^ k) (b i) = d i ^ k • b i :=
    HasEigenvector.pow_apply ⟨mem_eigenspace_iff.mpr (hbd i), b.toBasis.ne_zero i⟩ k
  have hle : ‖(T ^ k) v - P ((T ^ k) v)‖ ≤ (ρ * ‖lam‖) ^ k * ‖v - P v‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (pow_nonneg hr _) (norm_nonneg _)) ?_
    rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [← b.repr_apply_apply, hoff, b.repr_apply_of_eigenbasis (T ^ k) hpow]
    split_ifs with hi
    · simp
    · rw [norm_mul, norm_pow, ← mul_pow]
      have hdk : ‖d i‖ ^ k ≤ (ρ * ‖lam‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hρ i hi) _
      gcongr
  calc
    ‖P v‖ * ‖(T ^ k) v - P ((T ^ k) v)‖ ≤ ‖P v‖ * ((ρ * ‖lam‖) ^ k * ‖v - P v‖) := by
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ρ ^ k * ‖v - P v‖ * ‖P ((T ^ k) v)‖ := by
      rw [hproj, norm_smul, norm_pow, mul_pow]
      ring

end LinearMap
