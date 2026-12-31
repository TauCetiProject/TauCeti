/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Radial

/-!
# Normalization cut off to an annulus

On a real inner product space `E`, possibly infinite-dimensional, the normalization `z ↦ z / ‖z‖` is
smooth away from the origin, but it does not extend continuously to the origin. For `0 < a`, the map
`z ↦ k ‖z‖ • z`, where `k` is a smooth function on `ℝ` with compact support in `(0, ∞)` and
`k t = t⁻¹` on `[a, b]`, is smooth on all of `E`, agrees with the normalization on the annulus
`a ≤ ‖z‖ ≤ b`, vanishes near the origin and outside a ball, and has bounded derivative. Its support
is bounded but not compact when `E` is infinite-dimensional, so the bound on the derivative comes
from the bounds on the profile `k`.

## Main results

* `ContDiff.exists_norm_fderiv_comp_norm_smul_self_le`: the derivative of `z ↦ k ‖z‖ • z` is
  bounded, for `k` smooth with compact support in `(0, ∞)`.
* `NormedSpace.exists_contDiff_eq_normalize`: the normalization cut off to an annulus.
-/

public section

open Metric Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial vector field `z ↦ k ‖z‖ • z` has bounded derivative when `k` is smooth with compact
support in `(0, ∞)`. -/
theorem ContDiff.exists_norm_fderiv_comp_norm_smul_self_le {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) (hks : tsupport k ⊆ Ioi 0) :
    ∃ C, ∀ z : E, ‖fderiv ℝ (fun y : E ↦ k ‖y‖ • y) z‖ ≤ C := by
  obtain ⟨A, hA⟩ := hkc.exists_bound_of_continuous hk.continuous
  obtain ⟨B, hB⟩ := (hkc.deriv.mul_right (f' := fun t ↦ t)).exists_bound_of_continuous
    ((hk.continuous_deriv (by simp)).mul continuous_id)
  refine ⟨A + B, fun z ↦ ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases eq_or_ne z 0 with rfl | hz
  · -- The field vanishes near the origin.
    have h0 : (fun y : E ↦ k ‖y‖ • y) =ᶠ[nhds 0] fun _ ↦ 0 := by
      filter_upwards [(continuous_norm.tendsto (0 : E)).eventually
        (TauCeti.eventuallyEq_zero_of_tsupport_subset_Ioi hks norm_zero.le)] with y hy
      simp [hy]
    rw [h0.fderiv_eq, fderiv_fun_const]
    simpa using add_nonneg hA0 hB0
  have hnorm : HasFDerivAt (‖·‖) (fderiv ℝ (‖·‖) z) z :=
    ((contDiffAt_norm ℝ hz).differentiableAt one_ne_zero).hasFDerivAt
  have hle : ‖fderiv ℝ (fun y : E ↦ ‖y‖) z‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E)) (x₀ := z)
  have hd : HasFDerivAt (fun y : E ↦ k ‖y‖ • y) _ z :=
    (((hk.differentiable (by simp)) ‖z‖).hasDerivAt.comp_hasFDerivAt z hnorm).smul
      (hasFDerivAt_id z)
  rw [hd.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_smul_le _ _).trans ?_
    calc ‖k ‖z‖‖ * ‖ContinuousLinearMap.id ℝ E‖ ≤ A * 1 := by
          gcongr
          exacts [hA _, ContinuousLinearMap.norm_id_le]
      _ = A := mul_one A
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
    calc ‖deriv k ‖z‖‖ * ‖fderiv ℝ (‖·‖) z‖ * ‖z‖ ≤ ‖deriv k ‖z‖‖ * 1 * ‖z‖ := by gcongr
      _ = ‖deriv k ‖z‖ * ‖z‖‖ := by simp
      _ ≤ B := hB ‖z‖

/-- **Normalization cut off to an annulus.** For `a` and `ε` positive, there is a smooth map of the
whole inner product space, with bounded derivative, which is `z ↦ z / ‖z‖` for `a ≤ ‖z‖ ≤ b` and
vanishes for `‖z‖ ≤ a - ε` and for `b + ε ≤ ‖z‖`. -/
theorem NormedSpace.exists_contDiff_eq_normalize {a b ε : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    ∃ Q : E → E, ContDiff ℝ ∞ Q ∧ (∃ C, ∀ z, ‖fderiv ℝ Q z‖ ≤ C) ∧
      (∀ z, a ≤ ‖z‖ → ‖z‖ ≤ b → Q z = normalize z) ∧
      (∀ z, ‖z‖ ≤ a - ε → Q z = 0) ∧ ∀ z, b + ε ≤ ‖z‖ → Q z = 0 := by
  -- Shrink `ε` so that the profile is supported in `(0, ∞)`.
  wlog hεa : ε < a generalizing ε
  · obtain ⟨Q, hQ, hb, h1, h2, h3⟩ := this (half_pos ha) (half_lt_self ha)
    exact ⟨Q, hQ, hb, h1, fun z hz ↦ h2 z (by linarith), fun z hz ↦ h3 z (by linarith)⟩
  obtain ⟨ψ, hψ, -, hψ1, hψc, hψU⟩ := (isCompact_Icc (a := a) (b := b)).exists_contDiff_cutoff
    (isOpen_Ioo (a := a - ε) (b := b + ε)) (Icc_subset_Ioo (by linarith) (by linarith))
  have hψ0 : tsupport ψ ⊆ Ioi 0 := fun t ht ↦ (sub_pos.2 hεa).trans (hψU ht).1
  have hk : ContDiff ℝ ∞ fun t ↦ ψ t • t⁻¹ :=
    ContDiffOn.contDiff_smul_of_tsupport_subset
      (fun t ht ↦ (contDiffAt_inv ℝ (ne_of_gt ht)).contDiffWithinAt) isOpen_Ioi hψ.contDiffOn hψ0
  have hkc : HasCompactSupport fun t ↦ ψ t • t⁻¹ := hψc.smul_right
  have hks : (tsupport fun t ↦ ψ t • t⁻¹) ⊆ Ioi 0 := (tsupport_smul_subset_left _ _).trans hψ0
  have hzero : ∀ t, t ∉ Ioo (a - ε) (b + ε) → ψ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (hψU h)
  refine ⟨fun z ↦ (ψ ‖z‖ • ‖z‖⁻¹) • z, hk.comp_norm_smul_self hks,
    hk.exists_norm_fderiv_comp_norm_smul_self_le hkc hks, fun z h1 h2 ↦ ?_, fun z h ↦ ?_,
    fun z h ↦ ?_⟩
  · have : ψ ‖z‖ = 1 := interior_subset (hψ1 ⟨h1, h2⟩)
    simp [this, NormedSpace.normalize]
  · simp [hzero ‖z‖ fun h' ↦ h'.1.not_ge h]
  · simp [hzero ‖z‖ fun h' ↦ h'.2.not_ge h]
