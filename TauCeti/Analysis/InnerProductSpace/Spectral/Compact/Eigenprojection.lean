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
with `T` and `T†` and annihilate each other, and its nonzero eigenvalues are the eigenvalues of `T`
outside `F`.

## Main results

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

namespace IsStarNormal

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {T : E →L[𝕜] E}

/-- An eigenvalue of a normal operator `T` outside a finite set `F` is bounded in absolute value by
the norm of `T - ∑ μ ∈ F, μ • P μ`: its eigenvectors are killed by every `P μ` with `μ ∈ F`. -/
private theorem norm_le_norm_sub_sum_smul_starProjection_eigenspace (hT : IsStarNormal T)
    {F : Finset 𝕜} {ν : 𝕜} (hν : HasEigenvalue (T : Module.End 𝕜 E) ν) (hνF : ν ∉ F) :
    ‖ν‖ ≤ ‖T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection‖ := by
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  have hSv : (T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection) v = ν • v := by
    rw [sub_apply, sum_apply, Finset.sum_eq_zero fun μ hμ ↦ ?_, sub_zero]
    · exact mem_eigenspace_iff.1 hv.1
    · have hνμ : ν ≠ μ := (ne_of_mem_of_not_mem hμ hνF).symm
      rw [smul_apply, (starProjection_apply_eq_zero_iff _).2
        (isOrtho_iff_le.1 (hT.orthogonalFamily_eigenspaces.isOrtho hνμ) hv.1), smul_zero]
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hv.2)
  rw [← norm_smul, ← hSv]
  exact le_opNorm _ v

/-- The remainder `T - ∑ μ ∈ F, μ • P μ` of a normal operator is normal: the eigenprojections
commute with `T`, with `T†` and with each other. -/
private theorem isStarNormal_sub_sum_smul_starProjection_eigenspace (hT : IsStarNormal T)
    (F : Finset 𝕜) :
    IsStarNormal (T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection) := by
  set P : 𝕜 → E →L[𝕜] E := fun μ ↦ (eigenspace (T : Module.End 𝕜 E) μ).starProjection
  have hPsa (μ : 𝕜) : star (P μ) = P μ := (isSelfAdjoint_starProjection _).star_eq
  have hPT (μ : 𝕜) : Commute (P μ) T := hT.commute_starProjection_eigenspace μ
  have hPT' (μ : 𝕜) : Commute (P μ) (star T) := by
    simpa only [hPsa] using (hPT μ).star_star
  have hPP (μ ν : 𝕜) : Commute (P μ) (P ν) := by
    rcases eq_or_ne μ ν with rfl | h
    · exact .refl _
    · exact (hT.starProjection_eigenspace_mul_starProjection_eigenspace h).trans
        (hT.starProjection_eigenspace_mul_starProjection_eigenspace h.symm).symm
  -- `set` does not abstract `P μ` under the binder of the sum, so fold it by hand.
  have hsum : ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection =
      ∑ μ ∈ F, μ • P μ := rfl
  refine ⟨?_⟩
  rw [hsum, star_sub, star_sum]
  simp only [star_smul, hPsa]
  refine .sub_left (.sub_right hT.star_comm_self
    (.sum_right _ _ _ fun (μ : 𝕜) _ ↦ (hPT' μ).symm.smul_right μ))
    (.sum_left _ _ _ fun (ν : 𝕜) _ ↦ ?_)
  exact ((hPT ν).sub_right (.sum_right _ _ _ fun (μ : 𝕜) _ ↦ (hPP ν μ).smul_right μ)).smul_left _

/-- A nonzero eigenvalue of the remainder `T - ∑ μ ∈ F, μ • P μ` of a normal operator is an
eigenvalue of `T` outside `F`. -/
private theorem hasEigenvalue_of_hasEigenvalue_sub_sum_smul_starProjection_eigenspace
    (hT : IsStarNormal T) {F : Finset 𝕜} {ν : 𝕜} (hν0 : ν ≠ 0)
    (hν : HasEigenvalue
      ((T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection : E →L[𝕜] E) :
        Module.End 𝕜 E) ν) :
    HasEigenvalue (T : Module.End 𝕜 E) ν ∧ ν ∉ F := by
  set P : 𝕜 → E →L[𝕜] E := fun μ ↦ (eigenspace (T : Module.End 𝕜 E) μ).starProjection
  set S := T - ∑ μ ∈ F, μ • P μ with hS
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  have hSv : S v = ν • v := mem_eigenspace_iff.1 hv.1
  have hTP (μ : 𝕜) : T * P μ = μ • P μ := by
    ext x
    exact mem_eigenspace_iff.1 ((eigenspace (T : Module.End 𝕜 E) μ).starProjection_apply_mem x)
  -- For `μ ∈ F`, `P μ S = μ P μ - μ P μ = 0`, so `ν P μ v = P μ (S v) = 0`.
  have hPv {μ : 𝕜} (hμ : μ ∈ F) : P μ v = 0 := by
    have h0 : P μ * S = 0 := by
      rw [hS, mul_sub, Finset.mul_sum, Finset.sum_eq_single μ (fun l _ h ↦ by
        rw [mul_smul_comm, hT.starProjection_eigenspace_mul_starProjection_eigenspace h.symm,
          smul_zero]) (fun h ↦ (h hμ).elim), mul_smul_comm,
        (hT.commute_starProjection_eigenspace μ).eq, hTP,
        (isIdempotentElem_starProjection _).eq, sub_self]
    have : ν • P μ v = 0 := by
      rw [← map_smul, ← hSv, ← mul_apply_eq_comp, h0, zero_apply]
    exact (smul_eq_zero.1 this).resolve_left hν0
  -- Hence `T v = S v + ∑ μ ∈ F, μ • P μ v = ν v`.
  have hTv : T v = ν • v := by
    rw [show T v = S v + ∑ μ ∈ F, μ • P μ v by simp [hS], hSv,
      Finset.sum_eq_zero fun μ hμ ↦ by rw [hPv hμ, smul_zero], add_zero]
  refine ⟨hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 hTv, hv.2⟩, fun hνF ↦ hv.2 ?_⟩
  rw [← hPv hνF]
  exact (starProjection_eq_self_iff.2 (mem_eigenspace_iff.2 hTv)).symm

end RCLike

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
    hT.norm_le_norm_sub_sum_smul_starProjection_eigenspace μ.property.1 μ.property.2
  refine le_antisymm ?_ (Real.iSup_le hge (norm_nonneg _))
  -- `S = T (1 - ∑ μ ∈ F, P μ)` is compact, and it is normal.
  have hSc : IsCompactOperator S := by
    have hTP (μ : ℂ) : T * (eigenspace (T : Module.End ℂ E) μ).starProjection =
        μ • (eigenspace (T : Module.End ℂ E) μ).starProjection := by
      ext x
      exact mem_eigenspace_iff.1 ((eigenspace (T : Module.End ℂ E) μ).starProjection_apply_mem x)
    have : S = T * (1 - ∑ μ ∈ F, (eigenspace (T : Module.End ℂ E) μ).starProjection) := by
      simp only [hS, mul_sub, mul_one, Finset.mul_sum, hTP]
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
  have hge (μ : {μ : ℂ // HasEigenvalue (T : Module.End ℂ E) μ}) : ‖(μ : ℂ)‖ ≤ ‖T‖ := by
    simpa using hT.norm_le_norm_sub_sum_smul_starProjection_eigenspace μ.property
      (Finset.notMem_empty (μ : ℂ))
  refine le_antisymm ?_ (Real.iSup_le hge (norm_nonneg _))
  exact hT.norm_le_of_forall_hasEigenvalue hc (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    fun μ hμ ↦ le_ciSup ⟨‖T‖, Set.forall_mem_range.2 hge⟩ ⟨μ, hμ⟩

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
