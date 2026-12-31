/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Compactly supported approximation of differentiable functions

Let `f` be a differentiable function on a finite-dimensional real normed space, such that `f` and
its derivative lie in `Lᵖ(μ)`, `p < ∞`, for an arbitrary measure `μ`. Multiplying `f` by the
expanding smooth cutoffs of `TauCeti.exists_expanding_cutoff` gives differentiable functions with
compact support that converge to `f` in `Lᵖ` together with their derivatives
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

/-- **Cutting off a differentiable function.** Let `f` be differentiable, with `f` and its
derivative in `Lᵖ`, `p < ∞`. The derivative need not be continuous. Then there are differentiable
functions `g n` with compact support, bounded in norm by `f`, such that `g n → f` pointwise, and
`g n → f` and `fderiv ℝ (g n) → fderiv ℝ f` in the `Lᵖ` seminorm. -/
theorem exists_differentiable_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {p : ENNReal} (hp : p ≠ ⊤) {f : E → F} (hf : Differentiable ℝ f)
    (hfp : MemLp f p μ) (hdf : MemLp (fderiv ℝ f) p μ) :
    ∃ g : ℕ → E → F, (∀ n, Differentiable ℝ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, ‖g n x‖ ≤ ‖f x‖) ∧ (∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) ∧
      (∀ n, MemLp (fderiv ℝ (g n)) p μ) ∧
      Tendsto (fun n ↦ eLpNorm (g n - f) p μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (g n) - fderiv ℝ f) p μ) atTop (𝓝 0) := by
  obtain ⟨χ, C, hC, hχ, hχlim⟩ := exists_expanding_cutoff (E := E)
  obtain ⟨B, hB⟩ := hC.bddAbove_range
  have hχd (n) : Differentiable ℝ (χ n) := (hχ n).1.differentiable (by simp)
  have hle (n x) : ‖χ n x • f x‖ ≤ ‖f x‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2 x).1
  have hD (n x) : fderiv ℝ (fun y ↦ χ n y • f y) x =
      χ n x • fderiv ℝ f x + (fderiv ℝ (χ n) x).smulRight (f x) :=
    fderiv_fun_smul (hχd n x) (hf x)
  have hleD (n x) : ‖fderiv ℝ (fun y ↦ χ n y • f y) x‖ ≤ ‖fderiv ℝ f x‖ + B * ‖f x‖ := by
    refine (norm_fderiv_fun_smul_le (hχd n x) (hf x)).trans (add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2 x).1) ?_)
    gcongr
    exact ((hχ n).2.2 x).2.trans (hB (Set.mem_range_self n))
  have hlim (x) : Tendsto (fun n ↦ χ n x • f x) atTop (𝓝 (f x)) := by
    simpa only [one_smul] using (hχlim x).smul_const (f x)
  -- The derivative of the cutoff tends to zero, uniformly on the whole space.
  have hlimD (x) : Tendsto (fun n ↦ fderiv ℝ (fun y ↦ χ n y • f y) x) atTop
      (𝓝 (fderiv ℝ f x)) := by
    have h₀ : Tendsto (fun n ↦ (fderiv ℝ (χ n) x).smulRight (f x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [zero_mul] using hC.mul_const ‖f x‖)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      gcongr
      exact ((hχ n).2.2 x).2
    simpa only [hD, one_smul, add_zero] using ((hχlim x).smul_const (fderiv ℝ f x)).add h₀
  have hbd : MemLp (fun x ↦ ‖fderiv ℝ f x‖ + B * ‖f x‖) p μ :=
    hdf.norm.add (hfp.norm.const_mul B)
  have hmeas (n) : AEStronglyMeasurable (fderiv ℝ fun y ↦ χ n y • f y) μ := by
    rw [funext (hD n)]
    exact ((hχ n).1.continuous.aestronglyMeasurable.smul hdf.aestronglyMeasurable).add
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).aestronglyMeasurable_comp₂
        ((hχ n).1.continuous_fderiv (by simp)).aestronglyMeasurable hfp.aestronglyMeasurable)
  exact ⟨fun n x ↦ χ n x • f x, fun n ↦ ⟨(hχd n).smul hf, (hχ n).2.1.smul_right⟩, hle, hlim,
    fun n ↦ hbd.mono' (hmeas n) (.of_forall (hleD n)),
    tendsto_eLpNorm_smul_sub_of_ae_tendsto_one hp hfp
      (.of_forall fun n ↦ (hχ n).1.continuous.aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall fun x ↦ ((hχ n).2.2 x).1) (.of_forall hχlim),
    tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hp (.of_forall hmeas) hbd.eNorm
      (.of_forall fun n ↦ .of_forall fun x ↦
        eNorm_le_iff_norm_le.2 ((hleD n x).trans (Real.le_norm_self _)))
      (.of_forall hlimD)⟩

end TauCeti
