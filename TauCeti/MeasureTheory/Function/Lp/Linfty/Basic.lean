/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Essentially bounded functions and `L^∞` representatives

An `Lᵖ` class whose values are bounded almost everywhere by `M ≥ 0` is almost everywhere equal to
an element of `L^∞` of norm at most `M` (`TauCeti.exists_ae_eq_norm_le`). This is how bounds
obtained pointwise, for instance from a Sobolev embedding, are fed to estimates stated for `L^∞`
factors.

Two essentially bounded functions have a common essential bound
(`MeasureTheory.MemLp.exists_ae_norm_le_and_norm_le`). Interpolating between two `Lᵖ` functions,
for instance two essentially bounded ones, with a measurable weight in `[0, 1]` gives an `Lᵖ`
function (`MeasureTheory.MemLp.one_sub_smul_add_smul`).
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

/-- An `Lᵖ` function bounded almost everywhere by `M ≥ 0` is almost everywhere equal to an `L^∞`
function of norm at most `M`. -/
theorem exists_ae_eq_norm_le {α F : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup F] {w : Lp F p μ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ M) :
    ∃ g : Lp F ∞ μ, w =ᵐ[μ] g ∧ ‖g‖ ≤ M := by
  have hm := memLp_top_of_bound (Lp.aestronglyMeasurable w) M hw
  refine ⟨hm.toLp w, hm.coeFn_toLp.symm, Lp.norm_le_of_ae_bound_top hM ?_⟩
  filter_upwards [hw, hm.coeFn_toLp] with x h₁ h₂
  rwa [h₂]

/-- Two essentially bounded functions have a common essential bound. -/
theorem _root_.MeasureTheory.MemLp.exists_ae_norm_le_and_norm_le {α E F : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : α → E} {g : α → F} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) :
    ∃ B, ∀ᵐ x ∂μ, ‖f x‖ ≤ B ∧ ‖g x‖ ≤ B :=
  ⟨max (lpNorm f ∞ μ) (lpNorm g ∞ μ), by
    filter_upwards [ae_le_lpNorm_exponent_top hf, ae_le_lpNorm_exponent_top hg] with x h₁ h₂
      using ⟨h₁.trans (le_max_left _ _), h₂.trans (le_max_right _ _)⟩⟩

/-- The interpolation `(1 - w) f + w g` of two `Lᵖ` functions, for an almost everywhere strongly
measurable weight `w` with values in `[0, 1]`, is in `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.one_sub_smul_add_smul {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} {f g : α → E}
    (hf : MemLp f p μ) (hg : MemLp g p μ) {w : α → ℝ} (hw : AEStronglyMeasurable w μ)
    (hw01 : ∀ᵐ x ∂μ, w x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun x ↦ (1 - w x) • f x + w x • g x) p μ := by
  have hw' : MemLp w ∞ μ := memLp_top_of_bound hw 1 <| hw01.mono fun x hx ↦ by
    simpa [abs_of_nonneg hx.1] using hx.2
  exact (((memLp_top_const (1 : ℝ)).sub hw').smul hf).add (hw'.smul hg)

end TauCeti
