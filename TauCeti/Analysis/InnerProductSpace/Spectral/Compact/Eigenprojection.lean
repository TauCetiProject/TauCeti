/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import TauCeti.Analysis.InnerProductSpace.Spectral.Compact.Normal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# The eigenprojection expansion of a compact normal operator

Let `T` be a compact normal operator on a complex Hilbert space `E`. For `μ : ℂ` write
`P μ = (eigenspace T μ).starProjection` for the orthogonal projection onto the eigenspace of `T`
at `μ`, the *eigenprojection* of `T` at `μ`. It is `0` unless `μ` is an eigenvalue. This file
proves the spectral theorem for compact normal operators as an expansion in operator norm:

`T = ∑ μ, μ • P μ`,

where the sum converges unconditionally in operator norm
(`IsStarNormal.hasSum_smul_starProjection_eigenspace`). Only the nonzero eigenvalues contribute, and
they form a countable set with finite-dimensional eigenspaces that accumulates only at `0`
(`IsCompactOperator.countable_eigenvalues`, `IsCompactOperator.finite_eigenvalues_norm_ge`). The
error of a finite partial sum is computed exactly: for every finite set `F` of complex numbers,

`‖T - ∑ μ ∈ F, μ • P μ‖ = ⨆ μ ∉ F, ‖μ‖`,

the supremum running over the eigenvalues `μ` of `T` outside `F`; over an empty tail it is `0`
(`IsStarNormal.norm_sub_sum_smul_starProjection_eigenspace`). Taking `F = ∅`, the norm of `T` is
the supremum of the absolute values of its eigenvalues
(`IsStarNormal.norm_eq_iSup_norm_hasEigenvalue`).

The norm formula rests on `IsStarNormal.norm_le_of_forall_hasEigenvalue`: the norm of a compact
normal operator is its spectral radius, and its nonzero spectral values are eigenvalues. The
remainder `T - ∑ μ ∈ F, μ • P μ` is again compact and normal, because the eigenprojections commute
with `T` and `T†` and annihilate each other, and each of its nonzero eigenvalues is an eigenvalue
of `T` outside `F`. Conversely, for any bounded operator `T` on an inner product space over `ℝ` or
`ℂ`, normal or not, the norm of the remainder bounds every eigenvalue of `T` outside `F` in
absolute value (`ContinuousLinearMap.norm_le_norm_sub_sum_smul_starProjection_eigenspace`).

## Main results

* `ContinuousLinearMap.norm_le_norm_sub_sum_smul_starProjection_eigenspace`: for any bounded
  operator, an eigenvalue outside `F` is bounded in absolute value by the norm of
  `T - ∑ μ ∈ F, μ • P μ`.
* `IsStarNormal.norm_le_of_forall_hasEigenvalue`: a compact normal operator whose eigenvalues are
  bounded in absolute value by `c ≥ 0` has norm at most `c`.
* `IsStarNormal.norm_eq_iSup_norm_hasEigenvalue`: the norm of a compact normal operator is the
  supremum of the absolute values of its eigenvalues.
* `IsStarNormal.norm_sub_sum_smul_starProjection_eigenspace`: the norm of the tail of the
  eigenprojection expansion is the supremum of the absolute values of the omitted eigenvalues.
* `IsStarNormal.hasSum_smul_starProjection_eigenspace`: **the spectral theorem for compact normal
  operators**, `T = ∑ μ, μ • P μ` in operator norm.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer GTM 96 (1990), Section II.7
  (the spectral theorem for compact normal operators).
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, AMS GSM 99 (2009), Theorem 6.6 and
  equation (6.5) (the self-adjoint case).
-/

public section

open Module.End ContinuousLinearMap Submodule

namespace ContinuousLinearMap

open Polynomial

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An eigenvalue `ν` of a bounded operator `T` outside a finite set `F` is bounded in absolute
value by the norm of `T - ∑ μ ∈ F, μ • P μ`, where `P μ` is the orthogonal projection onto the
eigenspace of `T` at `μ`. `T` need not be normal. -/
theorem norm_le_norm_sub_sum_smul_starProjection_eigenspace (T : E →L[𝕜] E)
    [∀ μ, (eigenspace (T : Module.End 𝕜 E) μ).HasOrthogonalProjection] {F : Finset 𝕜} {ν : 𝕜}
    (hν : HasEigenvalue (T : Module.End 𝕜 E) ν) (hνF : ν ∉ F) :
    ‖ν‖ ≤ ‖T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection‖ := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  set S := T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection with hS
  -- `K = ker p(T)` with `p = ∏ μ ∈ F, (X - μ)` is closed, it contains the eigenspaces at
  -- `μ ∈ F`, it is invariant under `T` and hence under `S`, and it contains no eigenvector at `ν`.
  set p : 𝕜[X] := ∏ μ ∈ F, (X - C μ)
  set A : E →L[𝕜] E := aeval T p
  have hA {x : E} {μ : 𝕜} (hx : T x = μ • x) : A x = p.eval μ • x :=
    (LinearMap.congr_fun (toLinearMap_aeval T p) x).trans (aeval_apply_of_mem_apply_eq_smul hx)
  set K : Submodule 𝕜 E := LinearMap.ker (A : E →ₗ[𝕜] E)
  have hTK {x : E} (hx : x ∈ K) : T x ∈ K := by
    have : A * T = T * A := by
      simpa only [map_mul, aeval_X] using congrArg (aeval T) (mul_comm p X)
    rw [LinearMap.mem_ker, coe_coe] at hx ⊢
    rw [← mul_apply_eq_comp, this, mul_apply_eq_comp, hx, map_zero]
  have hPK (x : E) : (∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection) x ∈ K := by
    rw [sum_apply]
    refine K.sum_mem fun μ hμ ↦ ?_
    rw [smul_apply]
    refine K.smul_mem μ ?_
    have hmem := (eigenspace (T : Module.End 𝕜 E) μ).starProjection_apply_mem x
    rw [LinearMap.mem_ker, coe_coe, hA (mem_eigenspace_iff.1 hmem), eval_prod,
      Finset.prod_eq_zero hμ (by simp), zero_smul]
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  have hTv : T v = ν • v := mem_eigenspace_iff.1 hv.1
  have hvK : v ∉ K := by
    rw [LinearMap.mem_ker, coe_coe, hA hTv, smul_eq_zero, not_or, eval_prod]
    refine ⟨Finset.prod_ne_zero_iff.2 fun μ hμ h0 ↦ hνF ?_, hv.2⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
    exact h0 ▸ hμ
  -- With `d` the distance from `v` to `K`, `S (v - k) ∈ ν • v + K` gives `‖ν‖ d ≤ ‖S‖ ‖v - k‖`
  -- for every `k ∈ K`.
  have hd : 0 < Metric.infDist v (K : Set E) :=
    (A.isClosed_ker.notMem_iff_infDist_pos ⟨0, K.zero_mem⟩).1 hvK
  refine le_of_mul_le_mul_right ?_ hd
  conv_rhs => rw [Metric.infDist_eq_iInf, Real.mul_iInf_of_nonneg (norm_nonneg _)]
  refine le_ciInf fun ⟨k, hk⟩ ↦ ?_
  have hj : ν • v - S (v - k) ∈ K := by
    rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm, hS, sub_apply, hTv, sub_sub_cancel]
    exact K.add_mem (hPK v) (K.sub_mem (hTK hk) (hPK k))
  calc ‖ν‖ * Metric.infDist v (K : Set E)
      ≤ ‖ν‖ * dist v (ν⁻¹ • (ν • v - S (v - k))) :=
        mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem (K.smul_mem _ hj)) (norm_nonneg _)
    _ = ‖S (v - k)‖ := by
        rw [dist_eq_norm, ← norm_smul, smul_sub, smul_inv_smul₀ hν0, sub_sub_cancel]
    _ ≤ ‖S‖ * dist v k := by
        rw [dist_eq_norm]
        exact le_opNorm _ _

end ContinuousLinearMap

namespace IsStarNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E}

/-- A compact normal operator on a complex Hilbert space whose eigenvalues are bounded in absolute
value by `c ≥ 0` has norm at most `c`. -/
theorem norm_le_of_forall_hasEigenvalue (hT : IsStarNormal T) (hc : IsCompactOperator T)
    {c : ℝ} (hc0 : 0 ≤ c) (h : ∀ μ, HasEigenvalue (T : Module.End ℂ E) μ → ‖μ‖ ≤ c) :
    ‖T‖ ≤ c := by
  lift c to NNReal using hc0
  -- The norm is the spectral radius, and nonzero spectral values are eigenvalues.
  have : spectralRadius ℂ T ≤ c := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp
    · exact ENNReal.coe_le_coe.2 (h μ ((hc.hasEigenvalue_iff_mem_spectrum hμ0).2 hμ))
  rwa [IsStarNormal.spectralRadius_eq_nnNorm T, ENNReal.coe_le_coe] at this

/-- **The tail of the eigenprojection expansion.** For a compact normal operator `T` on a complex
Hilbert space and a finite set `F` of complex numbers, the operator norm of
`T - ∑ μ ∈ F, μ • P μ`, where `P μ` is the orthogonal projection onto the eigenspace at `μ`, is the
supremum of `‖μ‖` over the eigenvalues `μ` of `T` outside `F`. The supremum over an empty set of
eigenvalues is `0`. -/
theorem norm_sub_sum_smul_starProjection_eigenspace (hT : IsStarNormal T)
    (hc : IsCompactOperator T) (F : Finset ℂ) :
    ‖T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End ℂ E) μ).starProjection‖ =
      ⨆ μ : {μ : ℂ // HasEigenvalue (T : Module.End ℂ E) μ ∧ μ ∉ F}, ‖(μ : ℂ)‖ := by
  set S := T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End ℂ E) μ).starProjection with hS
  have hge (μ : {μ : ℂ // HasEigenvalue (T : Module.End ℂ E) μ ∧ μ ∉ F}) : ‖(μ : ℂ)‖ ≤ ‖S‖ :=
    T.norm_le_norm_sub_sum_smul_starProjection_eigenspace μ.property.1 μ.property.2
  refine le_antisymm ?_ (Real.iSup_le hge (norm_nonneg _))
  -- `S = T (1 - ∑ μ ∈ F, P μ)` is compact, and it is normal.
  have hSc : IsCompactOperator S := by
    have : S = T * (1 - ∑ μ ∈ F, (eigenspace (T : Module.End ℂ E) μ).starProjection) := by
      simp only [hS, mul_sub, mul_one, Finset.mul_sum, mul_starProjection_eigenspace]
    rw [this, FunLike.coe_mul_eq_comp]
    exact hc.comp_clm _
  have hsup0 : 0 ≤ ⨆ μ : {μ : ℂ // HasEigenvalue (T : Module.End ℂ E) μ ∧ μ ∉ F}, ‖(μ : ℂ)‖ :=
    Real.iSup_nonneg fun _ ↦ norm_nonneg _
  refine (hT.isStarNormal_sub_sum_smul_starProjection_eigenspace F).norm_le_of_forall_hasEigenvalue
    hSc hsup0 fun ν hν ↦ ?_
  rcases eq_or_ne ν 0 with rfl | hν0
  · simpa using hsup0
  -- A nonzero eigenvalue of `S` is an eigenvalue of `T` outside `F`.
  obtain ⟨hνT, hνF⟩ :=
    hT.hasEigenvalue_of_hasEigenvalue_sub_sum_smul_starProjection_eigenspace hν0 hν
  exact le_ciSup ⟨‖S‖, Set.forall_mem_range.2 hge⟩ ⟨ν, hνT, hνF⟩

/-- The norm of a compact normal operator on a complex Hilbert space is the supremum of the
absolute values of its eigenvalues. -/
theorem norm_eq_iSup_norm_hasEigenvalue (hT : IsStarNormal T) (hc : IsCompactOperator T) :
    ‖T‖ = ⨆ μ : {μ : ℂ // HasEigenvalue (T : Module.End ℂ E) μ}, ‖(μ : ℂ)‖ := by
  simpa using (hT.norm_sub_sum_smul_starProjection_eigenspace hc ∅).trans
    (Equiv.iSup_congr (Equiv.subtypeEquivRight (by simp)) fun _ ↦ rfl)

/-- **The spectral theorem for compact normal operators**, as an expansion in operator norm: a
compact normal operator `T` on a complex Hilbert space is the unconditionally convergent sum
`T = ∑ μ, μ • P μ` of its eigenvalues times the orthogonal projections onto the corresponding
eigenspaces. Only the countably many nonzero eigenvalues contribute. -/
theorem hasSum_smul_starProjection_eigenspace (hT : IsStarNormal T) (hc : IsCompactOperator T) :
    HasSum (fun μ : ℂ ↦ μ • (eigenspace (T : Module.End ℂ E) μ).starProjection) T := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  -- Only finitely many eigenvalues have absolute value at least `ε / 2`; a partial sum containing
  -- them has error at most `ε / 2`.
  refine ⟨(hc.finite_eigenvalues_norm_ge (half_pos hε)).toFinset, fun F hF ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, hT.norm_sub_sum_smul_starProjection_eigenspace hc F]
  refine (Real.iSup_le (fun μ ↦ ?_) (half_pos hε).le).trans_lt (half_lt_self hε)
  by_contra! h
  exact μ.property.2 (hF ((Set.Finite.mem_toFinset _).2 ⟨μ.property.1, h.le⟩))

end IsStarNormal
