/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Upper bounds for sums of energy projections

A bound on the energy of sums of vectors from a family of subspaces bounds the sum of their
orthogonal projections. This is the Hilbert-space step in the overlap estimate for additive
Schwarz methods (Brenner–Scott, *The Mathematical Theory of Finite Element Methods*,
Theorem 7.4.28; Toselli–Widlund, *Domain Decomposition Methods*, §§2.2 and 3.1–3.3).
The norm and energy estimates need no completeness of the ambient space. Adding a coarse
projection increases the upper bound by at most one.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] {W : ι → Submodule 𝕜 V} [∀ j, (W j).HasOrthogonalProjection]

/-- The real quadratic form of a sum of orthogonal projections is the sum of their energies. -/
theorem re_inner_sum_starProjection_apply_self (W : ι → Submodule 𝕜 V)
    [∀ j, (W j).HasOrthogonalProjection] (x : V) :
    RCLike.re ⟪(∑ j, (W j).starProjection) x, x⟫_𝕜 =
      ∑ j, ‖(W j).starProjection x‖ ^ 2 := by
  simp only [sum_apply, sum_inner, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [Submodule.starProjection_apply, Submodule.norm_coe] using
      (W j).re_inner_starProjection_eq_normSq x

/-- A bound on the energy of sums of subspace vectors bounds the norm of the projection sum. -/
theorem norm_sum_starProjection_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : ι → V, (∀ j, g j ∈ W j) → ‖∑ j, g j‖ ^ 2 ≤ C * ∑ j, ‖g j‖ ^ 2) :
    ‖∑ j, (W j).starProjection‖ ≤ C := by
  apply ContinuousLinearMap.norm_le_of_norm_sq_le_mul_re_inner _ hC
  intro x
  rw [re_inner_sum_starProjection_apply_self, sum_apply]
  exact h _ fun j ↦ (W j).starProjection_apply_mem x

/-- The sum of the local projection energies is bounded by the same constant as vector sums. -/
theorem sum_norm_starProjection_sq_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : ι → V, (∀ j, g j ∈ W j) → ‖∑ j, g j‖ ^ 2 ≤ C * ∑ j, ‖g j‖ ^ 2)
    (x : V) : ∑ j, ‖(W j).starProjection x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  rw [← re_inner_sum_starProjection_apply_self]
  exact ((le_abs_self _).trans
    ((∑ j, (W j).starProjection).abs_re_inner_map_self_le_opNorm x)).trans
    (mul_le_mul_of_nonneg_right (norm_sum_starProjection_le hC h) (sq_nonneg _))

/-- Adding a coarse projection increases the upper norm bound by at most one. -/
theorem norm_starProjection_add_sum_starProjection_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : ι → V, (∀ j, g j ∈ W j) → ‖∑ j, g j‖ ^ 2 ≤ C * ∑ j, ‖g j‖ ^ 2)
    (U : Submodule 𝕜 V) [U.HasOrthogonalProjection] :
    ‖U.starProjection + ∑ j, (W j).starProjection‖ ≤ C + 1 :=
  (norm_add_le _ _).trans ((add_le_add U.starProjection_norm_le
    (norm_sum_starProjection_le hC h)).trans_eq (add_comm _ _))

section Real

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype ι] {W : ι → Submodule ℝ V} [∀ j, (W j).HasOrthogonalProjection]

/-- The spectrum of the projection sum lies between zero and the vector-sum energy bound. -/
theorem spectrum_sum_starProjection_subset {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : ι → V, (∀ j, g j ∈ W j) → ‖∑ j, g j‖ ^ 2 ≤ C * ∑ j, ‖g j‖ ^ 2) :
    spectrum ℝ (∑ j, (W j).starProjection) ⊆ Set.Icc 0 C := by
  have hP := ContinuousLinearMap.isPositive_sum Finset.univ fun j _ ↦
    (Submodule.isSymmetricProjection_starProjection (W j)).isPositive
  intro μ hμ
  exact ⟨ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner _
    (fun x ↦ by simpa using hP.re_inner_nonneg_left x) hμ,
    (le_abs_self μ).trans ((spectrum.norm_le_norm_of_mem hμ).trans
      (norm_sum_starProjection_le hC h))⟩

/-- With a coarse energy projection the upper spectral endpoint increases by at most one. -/
theorem spectrum_starProjection_add_sum_starProjection_subset {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : ι → V, (∀ j, g j ∈ W j) → ‖∑ j, g j‖ ^ 2 ≤ C * ∑ j, ‖g j‖ ^ 2)
    (U : Submodule ℝ V) [U.HasOrthogonalProjection] :
    spectrum ℝ (U.starProjection + ∑ j, (W j).starProjection) ⊆ Set.Icc 0 (C + 1) := by
  have hP := (Submodule.isSymmetricProjection_starProjection U).isPositive.add
    (ContinuousLinearMap.isPositive_sum Finset.univ fun j _ ↦
      (Submodule.isSymmetricProjection_starProjection (W j)).isPositive)
  intro μ hμ
  exact ⟨ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner _
    (fun x ↦ by simpa using hP.re_inner_nonneg_left x) hμ,
    (le_abs_self μ).trans ((spectrum.norm_le_norm_of_mem hμ).trans
      (norm_starProjection_add_sum_starProjection_le hC h U))⟩

end Real

end TauCeti
