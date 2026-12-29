/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.Normed.Lp.Inclusion
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# Hilbert–Schmidt operators through the inclusions `ℓ¹ → ℓ² → ℓ∞`

Let `H` be a Hilbert space over `𝕜 = ℝ` or `ℂ`. A bounded operator `B : ℓ∞(ι) → H` has
square-summable columns, and a bounded operator `A : H → ℓ¹(ι)` has square-summable rows:

`∑ⱼ ‖B eⱼ‖² ≤ ‖B‖²` and `∑ⱼ ‖wⱼ‖² ≤ ‖A‖²`, where `⟪wⱼ, x⟫ = (A x)ⱼ`.

Completeness of `H` only serves to provide the representing vectors `wⱼ`: the column bound holds in
every inner product space, and so does the row bound whenever the `wⱼ` exist.

Both follow by averaging over signs: a signed sum `∑ⱼ εⱼ eⱼ` has norm at most one in `ℓ∞`, and
`|∑ⱼ εⱼ (A x)ⱼ| ≤ ‖A x‖₁`. In terms of the inclusions `ℓ¹ → ℓ²` and `ℓ² → ℓ∞` they say that
`ℓ² → ℓ∞ → H` and `H → ℓ¹ → ℓ²` are Hilbert–Schmidt, with Hilbert–Schmidt norm at most the norm of
`B` and of `A`.

## Main results

* `ContinuousLinearMap.sum_sq_norm_apply_single_le`: the column bound.
* `ContinuousLinearMap.sum_sq_norm_le_of_inner_eq_apply`: the row bound.
* `ContinuousLinearMap.hilbertSchmidtEnergy_comp_inclusionCLM_le`: `B ∘ (ℓ² → ℓ∞)` has
  Hilbert–Schmidt energy at most `‖B‖²`.
* `ContinuousLinearMap.hilbertSchmidtEnergy_inclusionCLM_comp_le`: `(ℓ¹ → ℓ²) ∘ A` has
  Hilbert–Schmidt energy at most `‖A‖²`.

## References

* M. Ullrich, Lean-SNumbers (Apache-2.0), <https://github.com/mario-ullrich/Lean-SNumbers>,
  blueprint Chapter 8: an earlier Lean formalization of the column and row bounds, used there for
  the Hilbert numbers of the inclusion `ℓ¹ → ℓ∞`.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace ContinuousLinearMap

variable {𝕜 ι κ H : Type*} [RCLike 𝕜]

section Bounds

variable [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Column bound.** The columns `B eⱼ` of a bounded operator `B : ℓ∞ → H` into an inner product
space satisfy `∑_{j ∈ J} ‖B eⱼ‖² ≤ ‖B‖²` for every finite `J`. -/
theorem sum_sq_norm_apply_single_le [DecidableEq ι] (B : ℓ^∞(ι, 𝕜) →L[𝕜] H) (J : Finset ι) :
    ∑ j ∈ J, ‖B (lp.single ∞ j 1)‖ ^ 2 ≤ ‖B‖ ^ 2 := by
  refine TauCeti.sum_norm_sq_le_sq_of_forall_norm_sum_units_smul_le 𝕜 _ fun ε ↦ ?_
  have hsum : ∑ j ∈ J, ε j • B (lp.single ∞ j 1) = B (∑ j ∈ J, lp.single ∞ j ((ε j : ℤ) : 𝕜)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [B.apply_lp_single j ((ε j : ℤ) : 𝕜), Int.cast_smul_eq_zsmul, Units.smul_def]
  have hnorm : ‖∑ j ∈ J, (lp.single ∞ j ((ε j : ℤ) : 𝕜) : ℓ^∞(ι, 𝕜))‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
    simp only [FunLike.coe_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
    split_ifs
    · rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    · simp
  rw [hsum]
  exact B.unit_le_opNorm _ hnorm

/-- **Row bound.** If `wⱼ` represents the `j`-th coordinate of a bounded operator `A : H → ℓ¹` on an
inner product space, `⟪wⱼ, x⟫ = (A x)ⱼ`, then `∑_{j ∈ J} ‖wⱼ‖² ≤ ‖A‖²` for every finite `J`. -/
theorem sum_sq_norm_le_of_inner_eq_apply (A : H →L[𝕜] ℓ¹(ι, 𝕜)) {w : ι → H}
    (hw : ∀ j x, ⟪w j, x⟫_𝕜 = A x j) (J : Finset ι) : ∑ j ∈ J, ‖w j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  refine TauCeti.sum_norm_sq_le_sq_of_forall_norm_sum_units_smul_le 𝕜 _ fun ε ↦ ?_
  set v := ∑ j ∈ J, ε j • w j
  -- Every inner product with the signed sum `v` is a signed sum of coordinates of `A x`.
  have hinner (x : H) : ‖⟪v, x⟫_𝕜‖ ≤ ‖A‖ * ‖x‖ := by
    calc ‖⟪v, x⟫_𝕜‖ ≤ ∑ j ∈ J, ‖⟪ε j • w j, x⟫_𝕜‖ := by
          rw [sum_inner]
          exact norm_sum_le _ _
      _ = ∑ j ∈ J, ‖A x j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h, hw]
      _ ≤ ‖A x‖ := by
          simpa using lp.sum_rpow_le_norm_rpow (p := 1) (by simp) (A x) J
      _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
  rw [← innerSL_apply_norm 𝕜 v]
  exact opNorm_le_bound _ (norm_nonneg A) fun x ↦ by simpa using hinner x

end Bounds

variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An operator `B : ℓ∞ → H` into an inner product space becomes Hilbert–Schmidt when restricted to
`ℓ²`, with Hilbert–Schmidt energy at most `‖B‖²`. -/
theorem hilbertSchmidtEnergy_comp_inclusionCLM_le (B : ℓ^∞(ι, 𝕜) →L[𝕜] H)
    (b : HilbertBasis κ 𝕜 ℓ²(ι, 𝕜)) :
    (B ∘L lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 2 ≤ ∞)).hilbertSchmidtEnergy b ≤
      ‖B‖ₑ ^ 2 := by
  classical
  rw [hilbertSchmidtEnergy_indep _ b (default : HilbertBasis ι 𝕜 ℓ²(ι, 𝕜)), eNorm_eq_nnNorm,
    hilbertSchmidtEnergy_le_sq_iff]
  intro J
  simpa [HilbertBasis.default_apply] using B.sum_sq_norm_apply_single_le J

/-- An operator `A : H → ℓ¹` on a Hilbert space becomes Hilbert–Schmidt when followed by the
inclusion into `ℓ²`, with Hilbert–Schmidt energy at most `‖A‖²`. -/
theorem hilbertSchmidtEnergy_inclusionCLM_comp_le (A : H →L[𝕜] ℓ¹(ι, 𝕜))
    (b : HilbertBasis κ 𝕜 H) :
    (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) one_le_two ∘L A).hilbertSchmidtEnergy b ≤ ‖A‖ₑ ^ 2 := by
  have := b.completeSpace
  set T := lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) one_le_two ∘L A with hT
  -- The energy of `T` is the energy of its adjoint, whose columns are the rows of `A`.
  rw [← T.hilbertSchmidtEnergy_adjoint b (default : HilbertBasis ι 𝕜 ℓ²(ι, 𝕜)), eNorm_eq_nnNorm,
    hilbertSchmidtEnergy_le_sq_iff]
  refine fun J ↦ A.sum_sq_norm_le_of_inner_eq_apply (fun j x ↦ ?_) J
  rw [adjoint_inner_left, HilbertBasis.inner_default_apply]
  simp [hT]

end ContinuousLinearMap
