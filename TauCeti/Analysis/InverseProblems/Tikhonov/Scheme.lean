/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.RegularizationScheme
public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
import TauCeti.Analysis.InverseProblems.Tikhonov.Saturation

/-!
# Tikhonov regularization is a regularization scheme

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces, the Tikhonov operators
`R_α = (α I + K* K)⁻¹ K*` form a regularization scheme as `α → 0⁺`: `R_α y → K† y` for every `y`
in the domain of the generalized inverse `K†`. Neither injectivity nor compactness of `K` is
assumed.

The exact-data error `R_α K x - x` has norm at most `‖x‖`, and at most `√α ‖z‖ / 2` when
`x = K* z`. Since the range of `K*` is dense in `(ker K)ᗮ`, the error tends to `0` for every
`x ∈ (ker K)ᗮ`. With the bound `‖R_α‖ ≤ 1 / (2 √α)`, an a priori choice `α(δ) → 0⁺` with
`δ² / α(δ) → 0` is regular.

## Main statements

* `TauCeti.norm_tikhonov_sub_le_norm`: `‖R_α K x - x‖ ≤ ‖x‖` for `α ≥ 0`.
* `TauCeti.norm_tikhonov_sub_le_of_adjoint_eq`: `‖R_α K x - x‖ ≤ √α ‖z‖ / 2` for `x = K* z` and
  `α > 0`.
* `TauCeti.tendsto_tikhonov_apply`: `R_α K x → x` as `α → 0⁺`, for `x ∈ (ker K)ᗮ`.
* `TauCeti.isRegularizationScheme_tikhonov`: `α ↦ R_α` is a regularization scheme as `α → 0⁺`.
* `TauCeti.isRegularParameterChoice_tikhonov`: an a priori choice `α(δ) > 0` with `α(δ) → 0` and
  `δ² / α(δ) → 0` is regular.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996:
  Theorem 4.1, p. 72, (5.1), p. 117, and Theorem 5.2, p. 118.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Theorem 16.5, p. 325.
-/

public section

open ContinuousLinearMap Filter Topology

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

namespace TauCeti

variable (K : X →L[𝕜] Y)

/-- The exact-data error of Tikhonov regularization is at most the datum: `‖R_α K x - x‖ ≤ ‖x‖`
for `α ≥ 0`. -/
theorem norm_tikhonov_sub_le_norm {α : ℝ} (hα : 0 ≤ α) (x : X) :
    ‖tikhonov K α (K x) - x‖ ≤ ‖x‖ := by
  by_cases hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)
  swap
  · -- `R_α = 0` when `α I + K* K` is not invertible.
    simp [tikhonov_def, Ring.inverse_non_unit _ hA]
  rcases hα.eq_or_lt with rfl | hα
  · -- For `α = 0` and `K* K` invertible, `R_0 K x = x`.
    rw [← eq_tikhonov_of_smul_add_adjoint_apply_eq K hA (x := x) (by simp), sub_self, norm_zero]
    exact norm_nonneg x
  have h := K.mul_norm_le_of_smul_add_adjoint_apply_eq (smul_add_adjoint_apply_tikhonov_sub K hA x)
  rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos hα] at h
  exact le_of_mul_le_mul_left h hα

/-- **The rate `O(√α)` in the range of `K*`.** For `x = K* z` and `α > 0`,
`‖R_α K x - x‖ ≤ √α ‖z‖ / 2`. -/
theorem norm_tikhonov_sub_le_of_adjoint_eq {α : ℝ} (hα : 0 < α) {x : X} {z : Y}
    (hx : adjoint K z = x) : ‖tikhonov K α (K x) - x‖ ≤ √α * ‖z‖ / 2 := by
  have hA := (tikhonov_spec K hα z).1
  -- The error solves the normal equation with datum `-α z`, so it is `-α R_α z`.
  have he : tikhonov K α (K x) - x = tikhonov K α (-((α : 𝕜) • z)) :=
    eq_tikhonov_of_smul_add_adjoint_apply_eq K hA (by
      rw [smul_add_adjoint_apply_tikhonov_sub K hA, map_neg, map_smul, hx])
  calc ‖tikhonov K α (K x) - x‖ ≤ 1 / (2 * √α) * (α * ‖z‖) := by
        rw [he]
        refine ((tikhonov K α).le_of_opNorm_le (norm_tikhonov_le K hα).2 _).trans_eq ?_
        rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
    _ = √α * ‖z‖ / 2 := by
        field_simp
        rw [Real.sq_sqrt hα.le]

variable {K}

/-- **Convergence for exact data.** For every `x` orthogonal to the kernel of `K`, `R_α K x → x`
as `α → 0⁺`. -/
theorem tendsto_tikhonov_apply {x : X} (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    Tendsto (fun α ↦ tikhonov K α (K x)) (𝓝[>] 0) (𝓝 x) := by
  rw [K.orthogonal_ker, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff] at hx
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Approximate `x` by `K* z`, for which the error is at most `√α ‖z‖ / 2`.
  obtain ⟨_, hv, hz⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hv
  rw [dist_eq_norm, ContinuousLinearMap.coe_coe] at hz
  have hlim : Tendsto (fun α : ℝ ↦ √α * ‖z‖ / 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun α : ℝ ↦ √α * ‖z‖ / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with α hα hα0
  have h1 := norm_tikhonov_sub_le_norm K (le_of_lt hα0) (x - adjoint K z)
  have h2 := norm_tikhonov_sub_le_of_adjoint_eq K hα0 (rfl : adjoint K z = adjoint K z)
  have hsplit : tikhonov K α (K x) - x =
      (tikhonov K α (K (x - adjoint K z)) - (x - adjoint K z)) +
        (tikhonov K α (K (adjoint K z)) - adjoint K z) := by
    rw [map_sub, map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

variable (K) in
/-- **Tikhonov regularization is a regularization scheme**: for every bounded operator `K`,
`R_α y → K† y` as `α → 0⁺` for every `y` in the domain of the generalized inverse `K†`. -/
theorem isRegularizationScheme_tikhonov :
    IsRegularizationScheme K (tikhonov K) (𝓝[>] 0) := by
  refine isRegularizationScheme_iff_forall_mem_orthogonal.2
    ⟨fun x hx ↦ tendsto_tikhonov_apply hx, fun z hz ↦ ?_⟩
  -- `R_α` vanishes on `(range K)ᗮ = ker K*`.
  have hz' : adjoint K z = 0 := by
    rw [K.orthogonal_range] at hz
    exact LinearMap.mem_ker.1 hz
  simp [tikhonov_def, hz']

variable (K) in
/-- **A priori parameter choice for Tikhonov regularization.** If `α(δ) > 0` for small `δ > 0`,
`α(δ) → 0` and `δ² / α(δ) → 0` as `δ → 0⁺`, then the choice `(δ, yᵟ) ↦ α(δ)` is regular. -/
theorem isRegularParameterChoice_tikhonov (α : ℝ → ℝ) (hpos : ∀ᶠ δ in 𝓝[>] 0, 0 < α δ)
    (h0 : Tendsto α (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] 0) (𝓝 0)) :
    IsRegularParameterChoice K (tikhonov K) (fun δ _ ↦ α δ) := by
  refine (isRegularizationScheme_tikhonov K).isRegularParameterChoice α
    (tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩) ?_
  -- The propagated noise is at most `δ / (2 √α(δ)) = √(δ² / α(δ)) / 2`.
  have hlim : Tendsto (fun δ ↦ √(δ ^ 2 / α δ) / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.sqrt.div_const 2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_nonneg (le_of_lt hδ) (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, hpos] with δ hδ hα
    have hδ' : 0 ≤ δ := le_of_lt hδ
    refine (mul_le_mul_of_nonneg_left (norm_tikhonov_le K hα).2 hδ').trans_eq ?_
    rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ']
    ring

end TauCeti
