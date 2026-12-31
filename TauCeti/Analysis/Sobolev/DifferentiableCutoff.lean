/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Compactly supported approximation of differentiable functions

Let `f` be a differentiable function on a finite-dimensional real normed space, such that `f` and
its derivative lie in `Lᵖ(μ)`, `p < ∞`, for an arbitrary measure `μ`. Multiplying `f` by expanding
smooth cutoffs `χ ((n + 1)⁻¹ • x)` gives differentiable functions with compact support that converge
to `f` in `Lᵖ` together with their derivatives
(`TauCeti.exists_differentiable_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub`).

The derivative of `f` need not be continuous. For `Cᵐ` functions, with `Cᵐ` approximants, see
`TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub` in
`TauCeti/Analysis/Sobolev/SmoothCutoff.lean`.
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Expanding smooth cutoffs `χ n` with values in `[-1, 1]` and derivatives bounded uniformly in
`n`, that are equal to `1` near each point for large `n`. -/
private theorem exists_seq_contDiff_cutoff [FiniteDimensional ℝ E] :
    ∃ (C : ℝ) (χ : ℕ → E → ℝ), (∀ n, ContDiff ℝ 1 (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n x, ‖χ n x‖ ≤ 1) ∧ (∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C) ∧
      ∀ x, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := (b.contDiff.continuous_fderiv (n := 1)
    one_ne_zero).bounded_above_of_compact_support (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ⟨C, fun n x ↦ b (((n : ℝ) + 1)⁻¹ • x), fun n ↦ b.contDiff.comp (contDiff_const_smul _),
    fun n ↦ b.hasCompactSupport.comp_smul (by positivity), fun n x ↦ ?_, fun n x ↦ ?_, fun x ↦ ?_⟩
  · rw [Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  · rw [fderiv_comp_smul, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))).trans (hC _)
  · have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
      simpa only [zero_smul] using hr.smul_const x
    filter_upwards [ht.eventually (eventually_eventually_nhds.2 b.eventuallyEq_one)] with n hn
    exact (continuous_const_smul ((n : ℝ) + 1)⁻¹).continuousAt.eventually hn

/-- **Cutting off a differentiable function.** Let `f` be differentiable, with `f` and its
derivative in `Lᵖ`, `p < ∞`. The derivative need not be continuous. Then there are differentiable
functions `g n` with compact support, bounded in norm by `f`, that agree with `f` near each point
for large `n`, such that `g n → f` and `fderiv ℝ (g n) → fderiv ℝ f` in the `Lᵖ` seminorm. -/
theorem exists_differentiable_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {p : ENNReal} (hp : p ≠ ⊤) {f : E → F} (hf : Differentiable ℝ f)
    (hfp : MemLp f p μ) (hdf : MemLp (fderiv ℝ f) p μ) :
    ∃ g : ℕ → E → F, (∀ n, Differentiable ℝ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, ‖g n x‖ ≤ ‖f x‖) ∧ (∀ x, ∀ᶠ n in atTop, g n =ᶠ[𝓝 x] f) ∧
      (∀ n, MemLp (fderiv ℝ (g n)) p μ) ∧
      Tendsto (fun n ↦ eLpNorm (g n - f) p μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (g n) - fderiv ℝ f) p μ) atTop (𝓝 0) := by
  obtain ⟨C, χ, hχ, hχc, hχ1, hχD, hχlim⟩ := exists_seq_contDiff_cutoff (E := E)
  have hχd (n) : Differentiable ℝ (χ n) := (hχ n).differentiable one_ne_zero
  -- Near each point, `χ n • f` agrees with `f` for large `n`.
  have hev (x) : ∀ᶠ n in atTop, (fun y ↦ χ n y • f y) =ᶠ[𝓝 x] f :=
    (hχlim x).mono fun n hn ↦ hn.mono fun y hy ↦ by simp only [hy, one_smul]
  have hle (n x) : ‖χ n x • f x‖ ≤ ‖f x‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 n x)
  have hD (n) : fderiv ℝ (fun y ↦ χ n y • f y) =
      fun x ↦ χ n x • fderiv ℝ f x + (fderiv ℝ (χ n) x).smulRight (f x) :=
    funext fun x ↦ fderiv_fun_smul (hχd n x) (hf x)
  have hleD (n x) : ‖fderiv ℝ (fun y ↦ χ n y • f y) x‖ ≤ ‖fderiv ℝ f x‖ + C * ‖f x‖ := by
    rw [hD]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 n x)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      gcongr
      exact hχD n x
  have hB : MemLp (fun x ↦ ‖fderiv ℝ f x‖ + C * ‖f x‖) p μ :=
    hdf.norm.add (hfp.norm.const_mul C)
  have hmeas (n) : AEStronglyMeasurable (fderiv ℝ fun y ↦ χ n y • f y) μ := by
    rw [hD]
    exact ((hχ n).continuous.aestronglyMeasurable.smul hdf.aestronglyMeasurable).add
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).aestronglyMeasurable_comp₂
        ((hχ n).continuous_fderiv one_ne_zero).aestronglyMeasurable hfp.aestronglyMeasurable)
  refine ⟨fun n x ↦ χ n x • f x, fun n ↦ ⟨(hχd n).smul hf, (hχc n).smul_right⟩, hle, hev,
    fun n ↦ hB.mono' (hmeas n) (.of_forall (hleD n)),
    tendsto_eLpNorm_smul_sub_of_ae_tendsto_one hp hfp
      (.of_forall fun n ↦ (hχ n).continuous.aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall (hχ1 n)) (.of_forall fun x ↦
        tendsto_const_nhds.congr' ((hχlim x).mono fun n hn ↦ hn.eq_of_nhds.symm)),
    tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hp (.of_forall hmeas) hB.eNorm
      (.of_forall fun n ↦ .of_forall fun x ↦
        eNorm_le_iff_norm_le.2 ((hleD n x).trans (Real.le_norm_self _)))
      (.of_forall fun x ↦ tendsto_const_nhds.congr' ((hev x).mono fun n h ↦ h.fderiv_eq.symm))⟩

end TauCeti
