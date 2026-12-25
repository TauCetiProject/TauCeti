/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PowerIteration.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectral.RayleighQuotient
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.Normed.Operator.PowerIteration

/-!
# Rayleigh quotients along power iteration

The Rayleigh quotient of `Tᵏ v` estimates a dominant eigenvalue `λ` of `T` without choosing a
normalization of the iterates. Suppose `T` has an orthonormal eigenbasis, every other eigenvalue
has modulus at most `ρ ‖λ‖` with `0 ≤ ρ < 1`, and `v` has a nonzero projection onto the
`λ`-eigenspace. Then the error is bounded by a constant times `ρ^(2k)`. This combines
`LinearMap.norm_starProjection_mul_norm_pow_apply_sub_le` with the quadratic accuracy of
`ContinuousLinearMap.sq_norm_mul_norm_rayleigh_sub_le`.

* `ContinuousLinearMap.sq_norm_starProjection_mul_norm_rayleigh_pow_apply_sub_le` gives the
  estimate in terms of the initial vector, including when an iterate vanishes.
* `ContinuousLinearMap.tendsto_rayleigh_pow_apply_of_tendsto_smul` gives convergence whenever
  rescaled iterates converge to a nonzero eigenvector.
* `ContinuousLinearMap.tendsto_rayleigh_pow_apply_of_semisimple` applies this criterion to
  a semisimple dominant eigenvalue using `Module.End.exists_tendsto_inv_pow_smul_pow_apply`.
* `ContinuousLinearMap.tendsto_rayleigh_pow_apply` gives convergence in an orthonormal eigenbasis
  under strict dominance when the initial projection is nonzero.

For the quadratic error of the Rayleigh quotient for symmetric matrices, see Peter Arbenz,
*Lecture Notes on Solving Large Scale Eigenvalue Problems*, ETH Zürich (2016),
(7.21)–(7.23), pp. 132–133.
-/

public section

open Filter Module.End
open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (T : E →L[𝕜] E)

/-- If some rescaling of the power iterates converges to a nonzero eigenvector of `T` for `λ`,
then the Rayleigh quotients of the original iterates converge to `λ`. -/
theorem tendsto_rayleigh_pow_apply_of_tendsto_smul {lam : 𝕜} {u v : E} {a : ℕ → 𝕜}
    (hu : HasEigenvector (T : E →ₗ[𝕜] E) lam u)
    (ha : Tendsto (fun k ↦ a k • (T ^ k) v) atTop (𝓝 u)) :
    Tendsto (fun k : ℕ ↦ T.rayleigh ((T ^ k) v)) atTop (𝓝 lam) := by
  have h : Tendsto (fun k ↦ T.rayleigh (a k • (T ^ k) v)) atTop (𝓝 (T.rayleigh u)) := by
    simp only [rayleigh_def]
    exact (ha.inner ((T.continuous.tendsto u).comp ha)).div (ha.norm.ofReal'.pow 2)
      (by simpa using hu.2)
  rw [T.rayleigh_eq_of_mem_eigenspace hu.1 hu.2] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually_ne hu.2] with k hk
  exact T.rayleigh_apply_smul _ (left_ne_zero_of_smul hk)

/-- Let `T` act on a finite-dimensional complex inner product space. Suppose `λ ≠ 0` is
semisimple and every other eigenvalue has strictly smaller modulus. Then the Rayleigh quotients
of the power iterates converge to `λ` whenever the initial vector lies outside the sum of the
other generalized eigenspaces. -/
theorem tendsto_rayleigh_pow_apply_of_semisimple {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (T : F →L[ℂ] F) {lam : ℂ}
    (hlam : lam ≠ 0) (hss : maxGenEigenspace (T : F →ₗ[ℂ] F) lam = eigenspace (T : F →ₗ[ℂ] F) lam)
    (hlt : ∀ μ, HasEigenvalue (T : F →ₗ[ℂ] F) μ → μ ≠ lam → ‖μ‖ < ‖lam‖)
    {v : F} (hv : v ∉ ⨆ (μ : ℂ) (_ : μ ≠ lam), maxGenEigenspace (T : F →ₗ[ℂ] F) μ) :
    Tendsto (fun k : ℕ ↦ T.rayleigh ((T ^ k) v)) atTop (𝓝 lam) := by
  obtain ⟨u, hu, hne, hlim⟩ :=
    exists_tendsto_inv_pow_smul_pow_apply (T : F →ₗ[ℂ] F) hlam hss hlt v
  simp only [← toLinearMap_pow, coe_coe] at hlim
  exact T.tendsto_rayleigh_pow_apply_of_tendsto_smul ⟨hu, hne.2 hv⟩ hlim

variable [Fintype ι] (b : OrthonormalBasis ι 𝕜 E) {d : ι → 𝕜}
  (hbd : ∀ i, T (b i) = d i • b i) {lam : 𝕜}
  [(eigenspace (T : E →ₗ[𝕜] E) lam).HasOrthogonalProjection]

include hbd

/-- **Squared rate for the Rayleigh quotients of power iterates.** Let `T` have an orthonormal
eigenbasis `b` with `T (b i) = d i • b i`. Suppose every `d i ≠ λ` has modulus at most `ρ ‖λ‖`
and lies within distance `c` of `λ`. Writing `P` for the
projection onto the `λ`-eigenspace, the error after `k` steps times `‖P v‖²` is bounded by
`c ρ^(2k) ‖v - P v‖²`. The estimate holds even if `P v = 0` or `λ = 0`. -/
theorem sq_norm_starProjection_mul_norm_rayleigh_pow_apply_sub_le {ρ c : ℝ}
    (hρ : ∀ i, d i ≠ lam → ‖d i‖ ≤ ρ * ‖lam‖)
    (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c) (v : E) (k : ℕ) :
    ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection v‖ ^ 2 *
        ‖T.rayleigh ((T ^ k) v) - lam‖ ≤
      c * ρ ^ (2 * k) * ‖v - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection v‖ ^ 2 := by
  have ht := (T : E →ₗ[𝕜] E).norm_starProjection_mul_norm_pow_apply_sub_le b hbd hρ v k
  rw [← toLinearMap_pow, coe_coe] at ht
  set P := (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
  set x := (T ^ k) v
  have hr := T.sq_norm_mul_norm_rayleigh_sub_le b d hbd hc x
  rw [mul_comm 2 k, pow_mul]
  -- The distance bound can be negative if there are no other eigenvalues.
  have hright : 0 ≤ c * (ρ ^ k) ^ 2 * ‖v - P v‖ ^ 2 := by
    rw [mul_right_comm]
    exact mul_nonneg ((mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans
      (T.sq_norm_mul_norm_rayleigh_sub_le b d hbd hc v)) (sq_nonneg _)
  by_cases hx : x = 0
  · -- If the iterate vanishes, either the eigenvalue or the initial projection vanishes.
    have hp : P x = lam ^ k • P v := by
      simpa only [← toLinearMap_pow, coe_coe] using
        b.starProjection_eigenspace_pow_apply_apply_of_eigenbasis
          (T := (T : E →ₗ[𝕜] E)) hbd lam k v
    rw [hx, map_zero] at hp
    rcases smul_eq_zero.mp hp.symm with h | h
    · simpa [hx, eq_zero_of_pow_eq_zero h] using hright
    · simpa [h] using hright
  refine le_of_mul_le_mul_left (a := ‖x‖ ^ 2) ?_ (by positivity)
  calc
    _ = ‖P v‖ ^ 2 * (‖x‖ ^ 2 * ‖T.rayleigh x - lam‖) := by ring
    _ ≤ ‖P v‖ ^ 2 * (c * ‖x - P x‖ ^ 2) := by gcongr
    _ = c * (‖P v‖ * ‖x - P x‖) ^ 2 := by ring
    _ ≤ ‖P x‖ ^ 2 * (c * (ρ ^ k) ^ 2 * ‖v - P v‖ ^ 2) := by
      rcases le_or_gt 0 c with hc0 | hc0
      · calc
          _ ≤ c * (ρ ^ k * ‖v - P v‖ * ‖P x‖) ^ 2 := by gcongr
          _ = _ := by ring
      · exact (mul_nonpos_of_nonpos_of_nonneg hc0.le (sq_nonneg _)).trans
          (mul_nonneg (sq_nonneg _) hright)
    _ ≤ _ := by gcongr; exact Submodule.norm_starProjection_apply_le _ x

/-- Let `T` have an orthonormal eigenbasis. If every eigenvalue other than `λ` has strictly
smaller modulus than `λ`, then the Rayleigh quotients along power iteration converge to `λ`
from any initial vector with a nonzero projection onto the `λ`-eigenspace. -/
theorem tendsto_rayleigh_pow_apply (hlt : ∀ i, d i ≠ lam → ‖d i‖ < ‖lam‖)
    {v : E} (hv : (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection v ≠ 0) :
    Tendsto (fun k : ℕ ↦ T.rayleigh ((T ^ k) v)) atTop (𝓝 lam) := by
  by_cases hlam : lam = 0
  · subst lam
    have hd (i : ι) : d i = 0 := by
      by_contra hi
      exact (norm_nonneg _).not_gt (by simpa using hlt i hi)
    have hT : T = 0 := by
      apply coe_injective
      exact b.toBasis.ext fun i ↦ by simp [hbd, hd]
    simp [hT]
  refine T.tendsto_rayleigh_pow_apply_of_tendsto_smul (a := fun k ↦ lam⁻¹ ^ k)
    ⟨Submodule.starProjection_apply_mem _ v, hv⟩ (b.tendsto_iff_forall_repr_tendsto.2 fun i ↦ ?_)
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, ← coe_coe (T ^ _), toLinearMap_pow,
    b.repr_pow_apply_of_eigenbasis (T := (T : E →ₗ[𝕜] E)) hbd,
    b.repr_starProjection_eigenspace_apply_of_eigenbasis hbd, ← mul_assoc, ← mul_pow]
  split_ifs with hi
  · simp [hi, hlam]
  have hi' : ‖lam⁻¹ * d i‖ < 1 := by
    rw [norm_mul, norm_inv, ← div_eq_inv_mul, div_lt_one (norm_pos_iff.2 hlam)]
    exact hlt i hi
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hi').mul_const (b.repr v i)

end ContinuousLinearMap
