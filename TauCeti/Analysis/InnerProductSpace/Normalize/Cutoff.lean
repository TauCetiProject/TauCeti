/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Radial.Rescale
import TauCeti.Topology.Algebra.Support

/-!
# Normalization cut off to an annulus

On a real inner product space `E`, possibly infinite-dimensional, the normalization `z ↦ z / ‖z‖` is
smooth away from the origin, but it does not extend continuously to the origin. For `0 < a`, the map
`z ↦ k ‖z‖ • z`, where `k` is a smooth function on `ℝ` with compact support in `(0, ∞)` and
`k t = t⁻¹` on `[a, b]`, is smooth on all of `E`, agrees with the normalization on the annulus
`a ≤ ‖z‖ ≤ b`, vanishes near the origin and outside a ball, and has bounded derivative. Its support
is bounded but not compact when `E` is infinite-dimensional, so the bound on the derivative comes
from the profile `k`, by `TauCeti.exists_norm_fderiv_radialRescale_le`.

## Main results

* `NormedSpace.exists_contDiff_eq_normalize`: the normalization cut off to an annulus.
-/

public section

open Metric Set TauCeti
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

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
  refine ⟨radialRescale fun t ↦ ψ t • t⁻¹,
    contDiff_radialRescale hk.contDiffOn
      ((eventuallyEq_zero_of_tsupport_subset_Ioi hks le_rfl).filter_mono nhdsWithin_le_nhds),
    exists_norm_fderiv_radialRescale_le (hk.of_le (by simp)) hkc, fun z h1 h2 ↦ ?_,
    fun z h ↦ ?_, fun z h ↦ ?_⟩
  · have : ψ ‖z‖ = 1 := interior_subset (hψ1 ⟨h1, h2⟩)
    simp [radialRescale_apply, this, NormedSpace.normalize]
  · exact radialRescale_of_eq_zero (by simp [hzero ‖z‖ fun h' ↦ h'.1.not_ge h])
  · exact radialRescale_of_eq_zero (by simp [hzero ‖z‖ fun h' ↦ h'.2.not_ge h])
