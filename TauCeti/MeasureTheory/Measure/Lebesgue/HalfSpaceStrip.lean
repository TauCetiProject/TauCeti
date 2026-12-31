/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# A half-space outside a tube has infinite volume

For a unit vector `e` of a finite-dimensional real inner product space of dimension at least two,
the set of all `w` with `a ≤ ⟪w, e⟫` and `b ≤ ‖w - ⟪w, e⟫ e‖`, that is the points of a half-space
at distance at least `b` from the line `ℝ e`, has infinite Haar measure
(`MeasureTheory.Measure.addHaar_setOf_le_inner_and_le_norm_sub_eq_top`). In the plane this is
the part of a half-plane outside a strip.

For `a, b ≥ 0` the set contains its double, so a finite measure would be `0`; but it has interior
points.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem addHaar_eq_top_of_nonneg (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : 1 < Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ {w | a ≤ ⟪w, e⟫ ∧ b ≤ ‖w - ⟪w, e⟫ • e‖} = ⊤ := by
  set S := {w | a ≤ ⟪w, e⟫ ∧ b ≤ ‖w - ⟪w, e⟫ • e‖}
  by_contra hS
  -- The set contains its double, so a finite measure is zero.
  have hsub : (2 : ℝ) • S ⊆ S := by
    rintro _ ⟨w, ⟨h₁, h₂⟩, rfl⟩
    have h : (2 : ℝ) • w - ⟪(2 : ℝ) • w, e⟫ • e = (2 : ℝ) • (w - ⟪w, e⟫ • e) := by
      rw [real_inner_smul_left, smul_sub, smul_smul]
    refine ⟨?_, ?_⟩
    · rw [real_inner_smul_left]
      linarith
    · rw [h, norm_smul, Real.norm_ofNat]
      linarith
  have hle := measureReal_mono hsub hS
  rw [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul, ← measureReal_def,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity)] at hle
  have hzero : μ.real S = 0 := by
    have h2 : (1 : ℝ) < 2 ^ Module.finrank ℝ E := one_lt_pow₀ one_lt_two (by lia)
    nlinarith [measureReal_nonneg (μ := μ) (s := S)]
  -- The set contains a nonempty open set.
  have hopen : IsOpen {w | a < ⟪w, e⟫ ∧ b < ‖w - ⟪w, e⟫ • e‖} := by
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨η, hη, heη⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank (𝕜 := ℝ)
    (Module.one_lt_rank_of_one_lt_finrank hE) e
  have hηe : ⟪η, e⟫ = 0 := by rwa [real_inner_comm]
  have hin : ⟪(a + 1) • e + (b + 1) • η, e⟫ = a + 1 := by
    simp [inner_add_left, real_inner_smul_left, hηe, he]
  have hne : {w | a < ⟪w, e⟫ ∧ b < ‖w - ⟪w, e⟫ • e‖}.Nonempty :=
    ⟨(a + 1) • e + (b + 1) • η, by rw [hin]; linarith, by
      rw [hin, add_sub_cancel_left, norm_smul, hη, Real.norm_of_nonneg (by positivity)]; linarith⟩
  have hsub' : {w | a < ⟪w, e⟫ ∧ b < ‖w - ⟪w, e⟫ • e‖} ⊆ S := fun w hw ↦ ⟨hw.1.le, hw.2.le⟩
  exact (hopen.measure_pos μ hne).ne'
    (measure_mono_null hsub' ((measureReal_eq_zero_iff hS).1 hzero))

/-- For a unit vector `e` in dimension at least two, the points `w` of the half-space `a ≤ ⟪w, e⟫`
at distance at least `b` from the line `ℝ e` form a set of infinite Haar measure. -/
theorem _root_.MeasureTheory.Measure.addHaar_setOf_le_inner_and_le_norm_sub_eq_top
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 1 < Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    (a b : ℝ) :
    μ {w | a ≤ ⟪w, e⟫ ∧ b ≤ ‖w - ⟪w, e⟫ • e‖} = ⊤ :=
  measure_mono_top (fun _ ↦ And.imp (le_max_left a 0).trans (le_max_left b 0).trans)
    (addHaar_eq_top_of_nonneg μ hE he (le_max_right a 0) (le_max_right b 0))

end TauCeti
