/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeadingEigenvector.Basic
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

/-!
# Simplicity of the leading eigenvalue

Let `M` be a symmetric operator on a real inner product space and `u` a leading unit eigenvector
of `M`, so that `b = ⟪u, M u⟫` is the largest eigenvalue of `M`. The leading unit eigenvector is
unique up to sign exactly when `b` is a simple eigenvalue, that is, when the eigenvalues of `M`
that are at least `b` are carried by the line through `u`:
`M.pointSpectralSubspace (Set.Ici b) = ℝ ∙ u`.

Uniqueness up to sign is what Davis–Kahan perturbation bounds deliver for the leading eigenvector
of a perturbed operator (`IsSelfAdjoint.leading_eigenvector_perturbation`), while spectral
projectors and eigenvalue counts are read off point-spectral subspaces. This file connects the
two descriptions. Combined with `LinearMap.IsSymmetric.coe_starProjection_pointSpectralSubspace`
and `Submodule.starProjection_singleton`, it identifies the spectral projector of `M` for
`[b, ∞)` with the orthogonal projection onto the line `ℝ ∙ u`, and combined with
`finrank_span_singleton` it shows that `b` is counted once among the eigenvalues of `M`.

## Main results

* `LinearMap.IsLeadingUnitEigenvector.pointSpectrumIn_orthogonal_Iio`: if every leading unit
  eigenvector is `±u`, every eigenvalue carried by the orthogonal complement of `u` is smaller
  than `⟪u, M u⟫`.
* `LinearMap.IsLeadingUnitEigenvector.pointSpectralSubspace_Ici_eq_span_singleton_iff`: for a
  symmetric `M` with leading unit eigenvector `u`, every leading unit eigenvector is `u` or `-u`
  exactly when `M.pointSpectralSubspace (Set.Ici ⟪u, M u⟫) = ℝ ∙ u`.
-/

public section

open scoped RealInnerProductSpace

namespace LinearMap.IsLeadingUnitEigenvector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : E →ₗ[ℝ] E} {u : E}

/-- If every leading unit eigenvector of `M` is `u` or `-u`, then every eigenvalue of `M` carried
by the orthogonal complement of `u` is smaller than the maximum Rayleigh quotient `⟪u, M u⟫`. -/
theorem pointSpectrumIn_orthogonal_Iio (hu : M.IsLeadingUnitEigenvector u)
    (huniq : ∀ v, M.IsLeadingUnitEigenvector v → v = u ∨ v = -u) :
    Module.End.PointSpectrumIn M (ℝ ∙ u)ᗮ (Set.Iio ⟪u, M u⟫) := by
  refine Module.End.pointSpectrumIn_iff.mpr fun y hy hy0 μ hμ ↦ ?_
  have hμb : μ ≤ ⟪u, M u⟫ := Module.End.pointSpectrumIn_iff.mp
    (Module.End.pointSpectrumIn_Iic_of_re_inner_apply_self_le (U := ⊤) fun x _ ↦ by
      simpa [real_inner_comm] using hu.inner_self_apply_le x) y Submodule.mem_top hy0 μ hμ
  rw [RCLike.ofReal_real_eq_id, id_eq] at hμ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
  have hyM : ⟪y, M y⟫ = μ * ‖y‖ ^ 2 := by
    rw [hμ, inner_smul_right, real_inner_self_eq_norm_sq]
  refine lt_of_le_of_ne hμb fun hμb' ↦ ?_
  -- the normalization `v` of `y` is a leading unit eigenvector orthogonal to `u`
  set v := ‖y‖⁻¹ • y
  have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, norm_ne_zero_iff.mpr hy0]
  have hvM : ⟪v, M v⟫ = ⟪u, M u⟫ := by
    simp only [v, map_smul, inner_smul_left, inner_smul_right, conj_trivial, hyM, ← hμb']
    field_simp
  have hv : M.IsLeadingUnitEigenvector v :=
    .of_norm_eq_one_of_le hv1 fun w ↦ hvM ▸ hu.inner_self_apply_le w
  have hvu : ⟪u, v⟫ = 0 := by simp [v, inner_smul_right, hy]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu.norm_eq_one])
  rcases huniq v hv with h | h <;> simp [h, hu0] at hvu

/-- **The leading eigenvalue is simple exactly when the leading unit eigenvector is unique up to
sign.** For a symmetric operator `M` on a real inner product space with a leading unit
eigenvector `u`, every leading unit eigenvector of `M` is `u` or `-u` exactly when the eigenvalues
of `M` that are at least the largest eigenvalue `⟪u, M u⟫` are carried by the line through `u`. -/
theorem pointSpectralSubspace_Ici_eq_span_singleton_iff (hM : M.IsSymmetric)
    (hu : M.IsLeadingUnitEigenvector u) :
    Module.End.pointSpectralSubspace M (Set.Ici ⟪u, M u⟫) = ℝ ∙ u ↔
      ∀ v, M.IsLeadingUnitEigenvector v → v = u ∨ v = -u := by
  refine ⟨fun h v hv ↦ hu.eq_or_eq_neg hM (fun y hyu hy ↦ ?_) hv, fun huniq ↦ ?_⟩
  · -- an eigenvector for `⟪u, M u⟫` lies on `ℝ ∙ u`, so one orthogonal to `u` vanishes
    have hyu' : y ∈ (ℝ ∙ u) ⊓ (ℝ ∙ u)ᗮ := by
      refine ⟨h ▸ Module.End.eigenspace_le_pointSpectralSubspace (μ := ⟪u, M u⟫) Set.self_mem_Ici
        ?_, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hyu⟩
      rwa [Module.End.mem_eigenspace_iff, RCLike.ofReal_real_eq_id, id_eq]
    simpa only [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] using hyu'
  · refine hM.pointSpectralSubspace_eq_span_singleton (γ := ⟪u, M u⟫) ?_ Set.self_mem_Ici ?_
    · rw [RCLike.ofReal_real_eq_id, id_eq]
      exact hu.apply_eq_smul hM
    · simpa only [Set.compl_Ici] using hu.pointSpectrumIn_orthogonal_Iio huniq

end LinearMap.IsLeadingUnitEigenvector
