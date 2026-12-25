/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PowerIteration.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectral.RayleighQuotient
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.DenselyOrdered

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
* `ContinuousLinearMap.tendsto_rayleigh_pow_apply` gives convergence under strict dominance
  when the starting vector has a nonzero component in the eigenspace.

For the quadratic error of the Rayleigh quotient for symmetric matrices, see Peter Arbenz,
*Lecture Notes on Solving Large Scale Eigenvalue Problems*, ETH Zürich (2016),
(7.21)–(7.23), pp. 132–133.
-/

public section

open Filter Module.End
open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] (T : E →L[𝕜] E) (b : OrthonormalBasis ι 𝕜 E) {d : ι → 𝕜}
  (hbd : ∀ i, T (b i) = d i • b i) {lam : 𝕜}
  [(eigenspace (T : E →ₗ[𝕜] E) lam).HasOrthogonalProjection]

include hbd

/-- **Squared rate for the Rayleigh quotients of power iterates.** Suppose every eigenvalue
other than `λ` has modulus at most `ρ ‖λ‖` and lies within distance `c` of `λ`. Writing `P` for the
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

/-- If every other eigenvalue has strictly smaller modulus than `λ`, then the Rayleigh
quotients along power iteration converge to `λ` from any initial vector with a nonzero
projection onto the `λ`-eigenspace. -/
theorem tendsto_rayleigh_pow_apply (hlt : ∀ i, d i ≠ lam → ‖d i‖ < ‖lam‖)
    {v : E} (hv : (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection v ≠ 0) :
    Tendsto (fun k : ℕ ↦ T.rayleigh ((T ^ k) v)) atTop (𝓝 lam) := by
  -- Choose one contraction factor for the finitely many other eigenvalues.
  obtain ⟨ρ, hρ, hρ1⟩ := (((Set.toFinite {i | d i ≠ lam}).image
    (fun i ↦ ‖d i‖ / ‖lam‖)).insert 0).exists_between' (Set.finite_singleton 1) (by
      rintro _ (rfl | ⟨i, hi, rfl⟩) _ rfl
      · exact one_pos
      · exact (div_lt_one ((norm_nonneg _).trans_lt (hlt i hi))).2 (hlt i hi))
  have hbound (i : ι) (hi : d i ≠ lam) : ‖d i‖ ≤ ρ * ‖lam‖ :=
    ((div_lt_iff₀ ((norm_nonneg _).trans_lt (hlt i hi))).1 (hρ _ (.inr ⟨i, hi, rfl⟩))).le
  obtain ⟨c, hc⟩ := (Set.finite_range fun i ↦ ‖d i - lam‖).bddAbove
  set P := (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun k ↦ c * ρ ^ (2 * k) * ‖v - P v‖ ^ 2 / ‖P v‖ ^ 2) (fun k ↦ ?_) ?_)
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact T.sq_norm_starProjection_mul_norm_rayleigh_pow_apply_sub_le b hbd hbound
      (fun i _ ↦ hc (Set.mem_range_self i)) v k
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one (hρ 0 (.inl rfl)).le (hρ1 1 rfl)
    simpa [mul_comm 2, pow_mul] using
      (((h.pow 2).const_mul c).mul_const (‖v - P v‖ ^ 2)).div_const (‖P v‖ ^ 2)

end ContinuousLinearMap
