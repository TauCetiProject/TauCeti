/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# From uniform approximation of continuous functions to approximation in `Lᵖ`

Let `μ` be a finite weakly regular measure on a normal space and let `p < ∞`. If the functions of a
set `S` approximate every continuous function uniformly almost everywhere, then they approximate
every function of `Lᵖ(μ)` in the `Lᵖ` seminorm
(`MeasureTheory.MemLp.exists_mem_eLpNorm_sub_lt_of_forall_ae_dist_lt`): continuous functions are
dense in `Lᵖ(μ)`, and a small uniform bound gives a small `Lᵖ` seminorm because `μ` is finite
(`MeasureTheory.exists_pos_forall_eLpNorm_lt_of_ae_eNorm_le`). Applied to the restriction of a
measure to a compact set `K`, it reduces density in `Lᵖ(K)` to uniform approximation on `K`, as in
the theorems of Weierstrass and Stone–Weierstrass.

## Main results

* `MeasureTheory.exists_pos_forall_eLpNorm_lt_of_ae_eNorm_le`: on a finite measure space, functions
  with a small enough uniform bound have small `Lᵖ` seminorm.
* `MeasureTheory.MemLp.exists_mem_eLpNorm_sub_lt_of_forall_ae_dist_lt`: uniform approximation of
  continuous functions implies approximation in `Lᵖ(μ)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

/-- On a finite measure space, for every `ε > 0` there is a `δ > 0` such that every function bounded
by `δ` almost everywhere has `Lᵖ` seminorm less than `ε`. -/
theorem MeasureTheory.exists_pos_forall_eLpNorm_lt_of_ae_eNorm_le {α E : Type*}
    [MeasurableSpace α] [TopologicalSpace E] [ContinuousENorm E] (μ : Measure α)
    [IsFiniteMeasure μ] (p : ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ f : α → E, AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, ‖f x‖ₑ ≤ δ) →
      eLpNorm f p μ < ε := by
  have hC : μ univ ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hε
  exact ⟨δ, hδ, fun f hf hfδ ↦ (eLpNorm_le_of_ae_eNorm_bound hf hfδ).trans_lt hδε⟩

/-- **Uniform approximation implies approximation in `Lᵖ`.** Let `μ` be a finite weakly regular
measure on a normal space and let `S` be a set of functions, measurable for `μ`, such that every
continuous function is within every `δ > 0` of a function of `S`, `μ`-almost everywhere. Then for
`p < ∞` every function in `Lᵖ(μ)` is within every `ε > 0` of a function of `S` in the `Lᵖ`
seminorm. -/
theorem MeasureTheory.MemLp.exists_mem_eLpNorm_sub_lt_of_forall_ae_dist_lt {X E : Type*}
    [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular] {S : Set (X → E)}
    (hSm : ∀ s ∈ S, AEStronglyMeasurable s μ)
    (hS : ∀ g : X → E, Continuous g → ∀ δ : ℝ, 0 < δ → ∃ s ∈ S, ∀ᵐ x ∂μ, dist (g x) (s x) < δ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : X → E} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s ∈ S, eLpNorm (f - s) p μ < ε := by
  obtain ⟨η, hη, hadd⟩ := exists_Lp_half E μ p hε
  obtain ⟨g, hfg, hg⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp hη.ne'
  obtain ⟨δ, hδ, hδη⟩ := exists_pos_forall_eLpNorm_lt_of_ae_eNorm_le (E := E) μ p hη.ne'
  obtain ⟨s, hs, hgs⟩ := hS g g.continuous δ hδ
  refine ⟨s, hs, ?_⟩
  have hgs' : eLpNorm (⇑g - s) p μ ≤ η := by
    refine (hδη _ (hg.aestronglyMeasurable.sub (hSm s hs)) ?_).le
    filter_upwards [hgs] with x hx
    rw [dist_eq_norm] at hx
    exact eNorm_le_coe.2 hx.le
  simpa using hadd (f - g) (g - s) hfg hgs'
